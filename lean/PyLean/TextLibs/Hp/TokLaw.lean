import PyLean.TextLibs.Hp.TokLoop

/-!
What each piece of the text says: the call that is made for it determines its characters, up to the closing mark and what stands inside a tag. Only
`</>` and a tag that is not finished at the end of the input are pieces without a call.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

/-- A name of a tag: a letter, and characters that are neither white space nor `/` nor `>`. -/
def Name (n : T) : Prop := ∃ c r, n = c :: r ∧ isAlpha c = true ∧ ∀ x ∈ r, tagCh x = true

/-- The text of a piece and the call for it. -/
inductive Says (C : Cfg) : T → Ev → Prop
  | data (t : T) : Says C t (.data t)
  /-- With `convert_charrefs`, outside of the elements whose content is taken as it is. -/
  | refs (t u : T) : C.convert = true → Html.unescape t = .ok u → Says C t (.data u)
  | starttag (n r : T) (attrs : Attrs) : Name n → Says C (cs "<" ++ n ++ r ++ cs ">") (.starttag (lower n) attrs)
  | startendtag (n r : T) (attrs : Attrs) : Name n → Says C (cs "<" ++ n ++ r ++ cs ">") (.startendtag (lower n) attrs)
  | endtag (n r : T) : Name n → Says C (cs "</" ++ n ++ r ++ cs ">") (.endtag (lower n))
  | charref (n e : T) : e = cs ";" ∨ e = [] → Says C (cs "&#" ++ n ++ e) (.charref n)
  | entityref (n e : T) : e = cs ";" ∨ e = [] → Says C (cs "&" ++ n ++ e) (.entityref n)
  | comment (c e : T) : e ∈ ["-->", "--!>", ">", "->", "", "-", "--", "--!"].map cs → Says C (cs "<!--" ++ c ++ e) (.comment c)
  /-- `<!` or `</` and something that is no declaration and no end tag. -/
  | bogus (o c e : T) : o = cs "<!" ∨ o = cs "</" → e = cs ">" ∨ e = [] → Says C (o ++ c ++ e) (.comment c)
  | decl (d e : T) : e = cs ">" ∨ e = [] → Says C (cs "<!" ++ d ++ e) (.decl d)
  | pi (d e : T) : e = cs ">" ∨ e = [] → Says C (cs "<?" ++ d ++ e) (.pi d)
  | unknown (d e : T) : e = cs "]]>" ∨ e = [] → Says C (cs "<![" ++ d ++ e) (.unknown d)

/-- One call that says the piece, or none for `</>`. -/
def Good (C : Cfg) (s : Seg) : Prop := s.text ≠ [] ∧ ((∃ e, s.evs = [e] ∧ Says C s.text e) ∨ (s.evs = [] ∧ s.text = cs "</>"))
/-- `<` or `</` and a letter: a tag. -/
def TagOpen (t : T) : Prop := ∃ c r, isAlpha c = true ∧ (t = 60 :: c :: r ∨ t = 60 :: 47 :: c :: r)

/-! ### What the patterns of the names and the ends read -/

theorem reads_set_star {p : Nat → Bool} {r : Rx} {s s' : At} (h : Reads r s s') (hr : r = .star (.set p)) : ∀ x ∈ s.rest.take (s'.pos - s.pos), p x = true := by
  induction h with
  | done => intro x hx; simp at hx
  | @round a s s1 s2 h1 hlt h2 _ ih =>
    cases hr
    cases h1 with
    | @set p s c r e1 p1 =>
      have ih := ih rfl
      simp only [] at ih
      obtain ⟨j, _, hj, _⟩ := reads_fwd h2
      simp only [] at hj
      intro x hx
      have e : s2.pos - s.pos = (s2.pos - (s.pos + 1)) + 1 := by omega
      rw [e1, e, List.take_succ_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact p1
      · exact ih x hx
  | _ => cases hr

theorem reads_one {p : Nat → Bool} {s s' : At} (h : Reads (.set p) s s') : ∃ c r, s.rest = c :: r ∧ p c = true ∧ s'.pos = s.pos + 1 ∧ s'.rest = r ∧ s'.caps = s.caps := by
  cases h with | set e p => exact ⟨_, _, e, p, rfl, rfl, rfl⟩

def Rx.noGrp : Rx → Bool
  | .grp _ _ => false
  | .seq a b | .alt a b => a.noGrp && b.noGrp
  | .star a => a.noGrp
  | _ => true
theorem reads_caps {r : Rx} {s s' : At} (h : Reads r s s') : r.noGrp = true → s'.caps = s.caps := by
  induction h with
  | seq _ _ h1 h2 => intro h; simp only [Rx.noGrp, Bool.and_eq_true] at h; rw [h2 h.2, h1 h.1]
  | left _ h1 => intro h; simp only [Rx.noGrp, Bool.and_eq_true] at h; exact h1 h.1
  | right _ h1 => intro h; simp only [Rx.noGrp, Bool.and_eq_true] at h; exact h1 h.2
  | round _ _ _ h1 h2 => intro h; rw [h2 h]; exact h1 h
  | grp => intro h; cases h
  | _ => intro _; rfl

/-- A letter and more characters of a kind, as a group. -/
theorem reads_name {p : Nat → Bool} {s s' : At} (h : Reads (.grp 1 (rx [.set isAlpha, .star (.set p)])) s s') :
    ∃ n, s'.caps = (1, n) :: s.caps ∧ n = s.rest.take (s'.pos - s.pos) ∧ s.pos < s'.pos ∧ ∃ c r, n = c :: r ∧ isAlpha c = true ∧ ∀ x ∈ r, p x = true := by
  cases h with
  | grp h => cases h with
    | @seq _ _ _ sA _ h1 h2 => cases h2 with
      | @seq _ _ _ sB _ h2 h3 => cases h3 with
        | eps =>
          obtain ⟨c, r, e1, e2, e3, e4, e5⟩ := reads_one h1
          have hs := reads_set_star h2 rfl
          obtain ⟨j, _, hj, _⟩ := reads_fwd h2
          have hc := reads_caps h2 rfl
          refine ⟨_, by rw [hc, e5], rfl, by simp only []; omega, c, _, ?_, e2, hs⟩
          simp only []
          have e : ∀ q : Nat, s.pos < q → q - s.pos = (q - (s.pos + 1)) + 1 := by intros; omega
          rw [e1, e, List.take_succ_cons, e4, e3]
          omega

theorem at0 (t : T) (a : Nat) : (atPos t a).rest = t.drop a ∧ (atPos t a).caps = [] := by
  refine ⟨?_, rfl⟩
  simp only [atPos]
  by_cases h : a ≤ t.length
  · congr 1; omega
  · rw [List.drop_eq_nil_of_le (as := t) (i := a) (by omega), List.drop_eq_nil_of_le (by omega)]

theorem tagfind_name {t : T} {a : Nat} {m : Mt} (ha : a ≤ t.length) (h : rmatch tagfindRx t a = some m) :
    ∃ n, m.group 1 = some n ∧ Name n ∧ n = (t.drop a).take n.length ∧ a + n.length ≤ m.stop := by
  obtain ⟨s', h', hm⟩ := (rmatch_law _ _ _).2 m h
  subst hm
  clear h
  cases h' with
  | @seq _ _ _ s1 _ h1 h2 =>
    obtain ⟨n, e1, e2, e3, e4⟩ := reads_name h1
    have hc := reads_caps h2 rfl
    obtain ⟨j, _, hj, _⟩ := reads_fwd h2
    obtain ⟨i, hi1, hi, _⟩ := reads_fwd h1
    obtain ⟨e5, e6⟩ := at0 t a
    have hp : (atPos t a).pos = a := by simp only [atPos]; omega
    have hn : n.length = i := by rw [e2, List.length_take]; omega
    refine ⟨n, ?_, e4, ?_, ?_⟩
    · simp only [Mt.group, hc, e1]; rfl
    · conv => lhs; rw [e2]
      rw [e5]; congr 1; omega
    · simp only []; omega

theorem entity_name {t : T} {m : Mt} (h : rmatch entityrefRx t 0 = some m) :
    ∃ n, m.group 1 = some n ∧ t.take (m.stop - 1) = cs "&" ++ n ∧ m.stop = n.length + 2 := by
  have h : rmatch entityrefRx t ((0 : Nat) : Int) = some m := h
  obtain ⟨s', h', hm⟩ := (rmatch_law _ _ _).2 m h
  subst hm
  clear h
  cases h' with
  | @seq _ _ _ s1 _ h1 h2 => cases h2 with
    | @seq _ _ _ s2 _ h2 h3 => cases h3 with
      | @seq _ _ _ s3 _ h3 h4 => cases h4 with
        | eps =>
          obtain ⟨c, r, a1, a2, a3, a4, a5⟩ := reads_one h1
          obtain ⟨n, e1, e2, e3, e4⟩ := reads_name h2
          obtain ⟨c', r', b1, b2, b3, b4, b5⟩ := reads_one h3
          obtain ⟨i, hi1, hi, _⟩ := reads_fwd h2
          obtain ⟨e5, e6⟩ := at0 t 0
          have hp : (atPos t ((0 : Nat) : Int)).pos = 0 := by simp [atPos]
          have hn : n.length = i := by rw [e2, List.length_take]; omega
          have hc : c = 38 := by simpa using a2
          refine ⟨n, ?_, ?_, by simp only []; omega⟩
          · simp only [Mt.group, b5, e1]; rfl
          · simp only []
            have e7 : s'.pos - 1 = n.length + 1 := by omega
            rw [e7]
            rw [e5, List.drop_zero] at a1
            rw [a1, List.take_succ_cons, hc]
            have : r.take n.length = n := by
              conv => rhs; rw [e2]
              rw [a4]; congr 1; omega
            rw [this]; rfl

/-! ### Cutting -/

theorem sl_eq {t : T} {a b : Nat} (h : a ≤ b) (hb : b ≤ t.length) : sl t a b = (t.take b).drop a := by
  rw [sl_nat t a b hb h, List.drop_take]

/-- A text up to `k`: its beginning, a middle and an end. -/
theorem cut3 {t : T} {a b k : Nat} (h1 : a ≤ b) (h2 : b ≤ k) (hk : k ≤ t.length) : t.take k = t.take a ++ sl t a b ++ (t.drop b).take (k - b) := by
  rw [sl_eq h1 (by omega)]
  have e1 : t.take b = t.take a ++ (t.take b).drop a := by
    conv => lhs; rw [← List.take_append_drop a (t.take b)]
    rw [List.take_take]; congr 2; omega
  rw [← e1]
  conv => lhs; rw [show k = b + (k - b) by omega, List.take_add]

theorem find_reads {t p : T} {b : Nat} (hn : ¬ find t p b < 0) : ∃ j : Nat, find t p b = j ∧ min b t.length ≤ j ∧ j + p.length ≤ t.length ∧ (t.drop j).take p.length = p := by
  have hb := find_bounds (t := t) (p := p) (Int.natCast_nonneg b)
  unfold find at hn hb ⊢
  cases h : findGo p (clamp t.length b) (slFrom t b) with
  | none => rw [h] at hn; exact absurd (by decide : (-1 : Int) < 0) hn
  | some j =>
    rw [h] at hb
    simp only [] at hb
    obtain ⟨h1, h2, h3⟩ := findGo_bounds p _ _ _ h
    refine ⟨j, rfl, by omega, by omega, ?_⟩
    unfold slFrom at h3
    rw [List.drop_drop] at h3
    have e : clamp t.length b + (j - clamp t.length b) = j := by omega
    rw [e] at h3
    exact (List.prefix_iff_eq_take.1 (List.isPrefixOf_iff_prefix.1 h3)).symm

theorem upTo_says {C : Cfg} {md md' : Md} {t p : T} {a b k : Nat} {ev : T → Ev} {evs : List Ev} (h : upTo md t p a b ev = .eat k evs md') (hp : p ≠ []) (hab : a ≤ b)
    (hs : ∀ d, Says C (t.take a ++ d ++ p) (ev d)) : 0 < k ∧ k ≤ t.length ∧ Good C ⟨t.take k, evs⟩ := by
  unfold upTo at h
  split at h
  · cases h
  · rename_i hn
    obtain ⟨j, e1, e2, e3, e4⟩ := find_reads hn
    have hp1 : 0 < p.length := List.length_pos_iff.2 hp
    cases h
    rw [e1]
    have hk : (j : Int).toNat + p.length = j + p.length := by omega
    rw [hk]
    refine ⟨by omega, e3, ?_, .inl ⟨_, rfl, ?_⟩⟩
    · intro h; have := congrArg List.length h; rw [List.length_take] at this; simp only [List.length_nil] at this; omega
    · simp only []
      rw [cut3 (a := a) (b := j) (by omega) (by omega) e3, show j + p.length - j = p.length by omega, e4]
      exact hs _

theorem starts_take {t p : T} (h : startsAt t p 0 = true) : t.take p.length = p := by
  unfold startsAt slFrom clamp at h
  exact (List.prefix_iff_eq_take.1 (List.isPrefixOf_iff_prefix.1 (by simpa using h))).symm

theorem take_of_starts {t p : T} (h : startsAt t p 0 = true) {a : Nat} (ha : a ≤ p.length) : t.take a = p.take a := by
  have := starts_take h
  rw [← this, List.take_take]; congr 1; omega

theorem nonempty_take {t : T} {k : Nat} (h : 0 < k) (hk : k ≤ t.length) : t.take k ≠ [] := by
  intro h; have := congrArg List.length h; rw [List.length_take] at this; simp only [List.length_nil] at this; omega

/-- A whole tag. -/
theorem tag_text {t : T} {a e : Nat} {g : Mt} (ha : a ≤ t.length) (he : tagEnd t a = some e) (hg : rmatch tagfindRx t a = some g) :
    ∃ n r, g.group 1 = some n ∧ Name n ∧ t.take e = t.take a ++ n ++ r ++ cs ">" ∧ e ≤ t.length ∧ a < e := by
  obtain ⟨n, g1, g2, g3, _⟩ := tagfind_name ha hg
  obtain ⟨h1, h2⟩ := tagEnd_spec he
  have hlast : (t.drop (e - 1)).take 1 = cs ">" := by
    unfold tagEnd at he
    split at he
    · cases he
    · split at he
      · rename_i m _ h62
        cases he
        unfold at? at h62
        rw [if_neg (by omega)] at h62
        have e1 : (((m.stop : Nat) : Int) - 1).toNat = m.stop - 1 := by omega
        rw [e1] at h62
        obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h62
        rw [List.drop_eq_getElem_cons h3, h4]; rfl
      · cases he
  have hnl : a + n.length ≤ t.length := by
    have := congrArg List.length g3; rw [List.length_take, List.length_drop] at this; omega
  have hne : a + n.length ≤ e - 1 := by
    -- no character of a name is `>`
    rcases Nat.lt_or_ge (e - 1) (a + n.length) with h | h
    · exfalso
      obtain ⟨c, r, rfl, n1, n2⟩ := g2
      have hc : ∀ x ∈ c :: r, x ≠ 62 := by
        intro x hx e
        subst e
        rcases List.mem_cons.1 hx with h | h
        · subst h; exact absurd n1 (by decide)
        · exact absurd (n2 _ h) (by decide)
      have hi : (c :: r)[e - 1 - a]? = some 62 := by
        rw [g3, List.getElem?_take, if_pos (by omega), List.getElem?_drop]
        have : a + (e - 1 - a) = e - 1 := by omega
        rw [this]
        have := congrArg (·[0]?) hlast
        have h0 : (cs ">")[0]? = some 62 := rfl
        rw [h0] at this
        simpa [List.getElem?_take, List.getElem?_drop] using this
      exact hc 62 (List.mem_of_getElem? hi) rfl
    · exact h
  refine ⟨n, sl t (a + n.length : Nat) (e - 1 : Nat), g1, g2, ?_, h2, h1⟩
  have h3 := cut3 (t := t) (a := a + n.length) (b := e - 1) (k := e) hne (by omega) h2
  rw [h3, show e - (e - 1) = 1 by omega, hlast, List.take_add]
  congr 4
  exact g3.symm

/-! ### The constructs -/

variable {C : Cfg} {md md' : Md} {t : T} {k : Nat} {evs : List Ev}

theorem startTok_says (ho : (rmatch starttagopenRx t 0).isSome = true) (h : startTok C md t = .eat k evs md') : 0 < k ∧ k ≤ t.length ∧ Good C ⟨t.take k, evs⟩ := by
  obtain ⟨c, r, ht, _⟩ := open_alpha ho
  have ha : 1 ≤ t.length := by rw [ht]; simp
  have h1 : t.take 1 = cs "<" := by rw [ht]; rfl
  unfold startTok at h
  split at h
  · rename_i e m he hm
    obtain ⟨n, r, g1, g2, g3, g4, g5⟩ := tag_text ha he hm
    rw [h1] at g3
    split at h
    · cases h
    · rename_i q attrs _
      simp only [g1, Option.getD_some] at h
      split at h
      · cases h; exact ⟨by omega, g4, nonempty_take (by omega) g4, .inl ⟨_, rfl, by rw [g3]; exact .starttag _ _ _ g2⟩⟩
      · split at h
        · cases h; exact ⟨by omega, g4, nonempty_take (by omega) g4, .inl ⟨_, rfl, by rw [g3]; exact .startendtag _ _ _ g2⟩⟩
        · cases h
          refine ⟨by omega, g4, nonempty_take (by omega) g4, .inl ⟨_, rfl, ?_⟩⟩
          have : sl t 0 (k : Int) = t.take k := by
            have := sl_eq (t := t) (a := 0) (b := k) (by omega) g4; simpa using this
          rw [this]; exact .data _
  · cases h

theorem endTok_says (ho : startsAt t (cs "</") 0 = true) (h : endTok md t = .eat k evs md') : 0 < k ∧ k ≤ t.length ∧ Good C ⟨t.take k, evs⟩ := by
  have h2 : t.take 2 = cs "</" := starts_take ho
  have hl : 2 ≤ t.length := starts_len ho
  unfold endTok at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i e m he hm
        obtain ⟨n, r, g1, g2, g3, g4, g5⟩ := tag_text hl he hm
        rw [h2] at g3
        simp only [g1, Option.getD_some] at h
        cases h
        exact ⟨by omega, g4, nonempty_take (by omega) g4, .inl ⟨_, rfl, by rw [g3]; exact .endtag _ _ g2⟩⟩
      · cases h
    · split at h
      · rename_i h3
        cases h
        have hlt : (2 : Int) < t.length := lt_of_sl (by omega) h3 (by decide)
        have h4 := cut3 (t := t) (a := 2) (b := 3) (k := 3) (by omega) (by omega) (by omega)
        have h5 : sl t ((2 : Nat) : Int) ((3 : Nat) : Int) = cs ">" := h3
        refine ⟨by omega, by omega, nonempty_take (by omega) (by omega), .inr ⟨rfl, ?_⟩⟩
        simp only []
        rw [h4, h2, h5]; rfl
      · exact upTo_says h (by decide) (Nat.le_refl _) fun d => by rw [h2]; exact .bogus _ _ _ (.inr rfl) (.inl rfl)

/-- What the end of a comment reads. -/
theorem close_text {s s' : At} (h : Reads commentcloseRx' s s') : s.rest.take (s'.pos - s.pos) = cs "-->" ∨ s.rest.take (s'.pos - s.pos) = cs "--!>" := by
  cases h with
  | seq h1 h2 => cases h2 with
    | seq h2 h3 => cases h3 with
      | seq h3 h4 => cases h4 with
        | seq h4 h5 => cases h5 with
          | eps =>
            obtain ⟨c1, r1, a1, a2, a3, a4, _⟩ := reads_one h1
            obtain ⟨c2, r2, b1, b2, b3, b4, _⟩ := reads_one h2
            obtain ⟨c4, r4, d1, d2, d3, d4, _⟩ := reads_one h4
            have a2 : c1 = 45 := by simpa using a2
            have b2 : c2 = 45 := by simpa using b2
            have d2 : c4 = 62 := by simpa using d2
            cases h3 with
            | left h3 =>
              obtain ⟨c3, r3, c1', c2', c3', c4', _⟩ := reads_one h3
              have c2' : c3 = 33 := by simpa using c2'
              right
              have e : s'.pos - s.pos = 4 := by omega
              rw [e, a1, ← a4, b1, ← b4, c1', ← c4', d1, a2, b2, c2', d2]; rfl
            | right h3 =>
              cases h3
              left
              have e : s'.pos - s.pos = 3 := by omega
              rw [e, a1, ← a4, b1, ← b4, d1, a2, b2, d2]; rfl
theorem abrupt_text {s s' : At} (h : Reads commentabruptcloseRx s s') : s.rest.take (s'.pos - s.pos) = cs ">" ∨ s.rest.take (s'.pos - s.pos) = cs "->" := by
  cases h with
  | seq h1 h2 => cases h2 with
    | seq h2 h3 => cases h3 with
      | eps =>
        obtain ⟨c2, r2, b1, b2, b3, b4, _⟩ := reads_one h2
        have b2 : c2 = 62 := by simpa using b2
        cases h1 with
        | left h1 =>
          obtain ⟨c1, r1, a1, a2, a3, a4, _⟩ := reads_one h1
          have a2 : c1 = 45 := by simpa using a2
          right
          have e : s'.pos - s.pos = 2 := by omega
          rw [e, a1, ← a4, b1, a2, b2]; rfl
        | right h1 =>
          cases h1
          left
          have e : s'.pos - s.pos = 1 := by omega
          rw [e, b1, b2]; rfl

/-- Where a comment is closed, and by what. -/
theorem comment_key {t : T} (hl : 4 ≤ t.length) {m : Mt} (hm : ((rmatch commentabruptcloseRx t 4).orElse fun _ => rsearch commentcloseRx' t 4) = some m) :
    4 ≤ m.start ∧ m.start < m.stop ∧ m.stop ≤ t.length ∧ (t.drop m.start).take (m.stop - m.start) ∈ ["-->", "--!>", ">", "->"].map cs := by
  cases h1 : rmatch commentabruptcloseRx t 4 with
  | some x =>
    rw [h1] at hm; cases hm
    have hb := rmatch_bounds h1; have hl1 : commentabruptcloseRx.least = 1 := rfl
    have h1 : rmatch commentabruptcloseRx t ((4 : Nat) : Int) = some m := h1
    obtain ⟨s', h5, h6⟩ := (rmatch_law _ _ _).2 m h1
    have hp : (atPos t ((4 : Nat) : Int)).pos = 4 := by simp only [atPos]; omega
    have hms : m.start = 4 := by rw [h6]; exact hp
    have hmp : m.stop = s'.pos := by rw [h6]
    have := abrupt_text h5
    rw [(at0 t 4).1, hp, ← hmp] at this
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hms]; rcases this with h | h <;> rw [h] <;> decide
  | none =>
    rw [h1] at hm
    have hm : rsearch commentcloseRx' t 4 = some m := hm
    have hb := rsearch_bounds hm; have hl1 : commentcloseRx'.least = 3 := rfl
    have h2 := rsearch_law commentcloseRx' t 4
    rw [hm] at h2
    obtain ⟨j, h7, h8, ⟨s', h5, h6, _⟩, _⟩ := h2
    have := close_text h5
    have hp : (atPos t (4 : Int)).pos = 4 := by simp only [atPos]; omega
    have hr : ((atPos t (4 : Int)).skip j).rest = t.drop m.start := by
      show (atPos t ((4 : Nat) : Int)).rest.drop j = _
      rw [(at0 t 4).1, List.drop_drop, h8, hp]
    have hq : ((atPos t (4 : Int)).skip j).pos = m.start := h8.symm
    rw [hr, hq] at this
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [h6]
    rcases this with h | h <;> rw [h] <;> decide

theorem commentTok_says (ho : startsAt t (cs "<!--") 0 = true) (h : commentTok md t = .eat k evs md') : 0 < k ∧ k ≤ t.length ∧ Good C ⟨t.take k, evs⟩ := by
  have h4 : t.take 4 = cs "<!--" := starts_take ho
  have hl : 4 ≤ t.length := starts_len ho
  unfold commentTok at h
  split at h
  · cases h
  · rename_i m hm
    cases h
    have key := comment_key hl hm
    obtain ⟨k1, k2, k3, k4⟩ := key
    refine ⟨by omega, k3, nonempty_take (by omega) k3, .inl ⟨_, rfl, ?_⟩⟩
    simp only []
    rw [cut3 k1 (Nat.le_of_lt k2) k3, h4]
    refine .comment _ _ ?_
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at k4 ⊢
    rcases k4 with h | h | h | h <;> simp only [h, true_or, or_true]

theorem piTok_says (ho : startsAt t (cs "<?") 0 = true) (h : piTok md t = .eat k evs md') : 0 < k ∧ k ≤ t.length ∧ Good C ⟨t.take k, evs⟩ := by
  have h2 : t.take 2 = cs "<?" := starts_take ho
  have hl : 2 ≤ t.length := starts_len ho
  unfold piTok at h
  split at h
  · cases h
  · rename_i m hm
    cases h
    have hb := rsearch_bounds hm; have hl1 : picloseRx.least = 1 := rfl
    have h2' := rsearch_law picloseRx t 2
    rw [hm] at h2'
    obtain ⟨j, h7, h8, ⟨s', h5, h6, _⟩, _⟩ := h2'
    obtain ⟨c, r, a1, a2, a3, _⟩ := reads_one h5
    have a2 : c = 62 := by simpa using a2
    have hp : (atPos t (2 : Int)).pos = 2 := by simp only [atPos]; omega
    have hr : ((atPos t (2 : Int)).skip j).rest = t.drop m.start := by
      show (atPos t ((2 : Nat) : Int)).rest.drop j = _
      rw [(at0 t 2).1, List.drop_drop, h8, hp]
    have hq : ((atPos t (2 : Int)).skip j).pos = m.start := h8.symm
    rw [hr] at a1
    have e1 : m.stop - m.start = 1 := by omega
    refine ⟨by omega, by omega, nonempty_take (by omega) (by omega), .inl ⟨_, rfl, ?_⟩⟩
    simp only []
    rw [cut3 (a := 2) (b := m.start) (by omega) (by omega) (by omega), h2, e1, a1, a2]
    exact .pi _ _ (.inl rfl)

theorem declTok_says (ho : startsAt t (cs "<!") 0 = true) (h : declTok C md t = .eat k evs md') : 0 < k ∧ k ≤ t.length ∧ Good C ⟨t.take k, evs⟩ := by
  have h2 : t.take 2 = cs "<!" := starts_take ho
  have hl : 2 ≤ t.length := starts_len ho
  unfold declTok at h
  split at h
  · rename_i c
    have h9 := c.1
    have hl9 : 9 ≤ t.length := by
      have := congrArg List.length h9
      unfold sl at this; rw [clamp_of (by omega), clamp_of (by omega), List.length_drop, List.length_take] at this
      have h' : (cs "<![CDATA[").length = 9 := rfl
      omega
    have h3 : t.take 3 = cs "<![" := by
      have e : sl t 0 9 = t.take 9 := by have := sl_eq (t := t) (a := 0) (b := 9) (by omega) hl9; simpa using this
      rw [e] at h9
      have := congrArg (List.take 3) h9; rw [List.take_take] at this; exact this
    exact upTo_says h (by decide) (by omega) fun d => by rw [h3]; exact .unknown _ _ (.inl rfl)
  · split at h
    · exact upTo_says h (by decide) (by omega) fun d => by rw [h2]; exact .decl _ _ (.inl rfl)
    · exact upTo_says h (by decide) (Nat.le_refl _) fun d => by rw [h2]; exact .bogus _ _ _ (.inl rfl) (.inl rfl)

theorem split_at {t p : T} (h : startsAt t p 0 = true) : t = p ++ t.drop p.length := by
  conv => lhs; rw [← List.take_append_drop p.length t]
  rw [starts_take h]

theorem prefix_starts {t p q : T} (h : startsAt t p 0 = true) (hq : q.isPrefixOf p = true) : startsAt t q 0 = true := by
  unfold startsAt slFrom clamp at h ⊢
  have h1 := List.isPrefixOf_iff_prefix.1 h
  exact List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 hq).trans h1)

theorem mapLoop_prefix (f : List Nat → Nat → List Nat → List Nat) : ∀ (s b : List Nat) (o : UnicodeObj.CaseOut), o.res <+: (UnicodeObj.mapLoop f b s o).res
  | [], _, o => List.prefix_refl _
  | c :: s, b, o => by
    rw [UnicodeObj.mapLoop]
    exact (List.prefix_append _ _).trans (mapLoop_prefix f s _ (UnicodeObj.emit o (f b c s)))
theorem lower_pi (r : T) : [60, 63] <+: lower (60 :: 63 :: r) := by
  unfold lower UnicodeObj.doLower UnicodeObj.doUpperOrLower
  rw [UnicodeObj.mapLoop, UnicodeObj.mapLoop]
  refine List.IsPrefix.trans ?_ (mapLoop_prefix _ r _ _)
  have h1 : UnicodeObj.toLowerFull 60 = [60] := by decide +kernel
  have h2 : UnicodeObj.toLowerFull 63 = [63] := by decide +kernel
  simp [UnicodeObj.emit, UnicodeObj.startOut, UnicodeObj.lowerUcs4, h1, h2]

/-- A construct that the end of the input finds unfinished: one call that says it, or a tag. -/
theorem unfinished_says (tok : Tok) (ho : openTok C md t = some tok) : Good C ⟨t, unfinished C t⟩ ∨ (unfinished C t = [] ∧ TagOpen t) := by
  have ne : ∀ p : T, p ≠ [] → startsAt t p 0 = true → t ≠ [] := by
    intro p hp h e; have := starts_len h; rw [e] at this; exact hp (List.eq_nil_of_length_eq_zero (by simpa using this))
  unfold unfinished
  by_cases c1 : (rmatch starttagopenRx t 0).isSome = true
  · rw [if_pos c1]; obtain ⟨c, r, h, ha⟩ := open_alpha c1; exact .inr ⟨rfl, c, r, ha, .inl h⟩
  rw [if_neg c1]
  by_cases c2 : startsAt t (cs "</") 0 = true
  · rw [if_pos c2]
    split
    · exact .inl ⟨ne _ (by decide) c2, .inl ⟨_, rfl, .data _⟩⟩
    · split
      · rename_i c4; obtain ⟨c, r, h, ha⟩ := end_alpha c4; exact .inr ⟨rfl, c, r, ha, .inr h⟩
      · refine .inl ⟨ne _ (by decide) c2, .inl ⟨_, rfl, ?_⟩⟩
        have h := split_at c2
        have := Says.bogus (C := C) (cs "</") (t.drop 2) [] (.inr rfl) (.inr rfl)
        rw [List.append_nil] at this
        have e : cs "</" ++ t.drop 2 = t := h.symm
        rw [e] at this; exact this
  rw [if_neg c2]
  by_cases c5 : startsAt t (cs "<!--") 0 = true
  · rw [if_pos c5]
    refine .inl ⟨ne _ (by decide) c5, .inl ⟨_, rfl, ?_⟩⟩
    have h := split_at c5
    have hl : 4 ≤ t.length := starts_len c5
    have h4 : slFrom t (0 + 4) = t.drop 4 := slFrom_nat t 4 hl
    -- what the comment ends with
    have key : ∀ (e : T), e ∈ ["", "-", "--", "--!"].map cs → e.isSuffixOf (t.drop 4) = true → commentEnd t 0 = t.length - e.length →
        Says C t (.comment (sl t 4 (commentEnd t 0))) := by
      intro e he hs hc
      obtain ⟨c, hc2⟩ := List.isSuffixOf_iff_suffix.1 hs
      have hlen : c.length + e.length = t.length - 4 := by have := congrArg List.length hc2; simpa using this
      have e1 : commentEnd t 0 = ((4 + c.length : Nat) : Int) := by rw [hc]; omega
      have e2 : sl t 4 (commentEnd t 0) = c := by
        have := sl_nat t 4 (4 + c.length) (by omega) (by omega)
        rw [e1]
        have e3 : sl t 4 ((4 + c.length : Nat) : Int) = (t.drop 4).take (4 + c.length - 4) := this
        rw [e3, ← hc2]; simp
      rw [e2]
      have := Says.comment (C := C) c e (by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with h | h | h | h <;> simp only [h, true_or, or_true])
      rw [List.append_assoc, hc2] at this
      have e4 : cs "<!--" ++ t.drop 4 = t := h.symm
      rw [e4] at this; exact this
    have hce : commentEnd t 0 = if (cs "--!").isSuffixOf (t.drop 4) then (t.length : Int) - 3 else if (cs "--").isSuffixOf (t.drop 4) then (t.length : Int) - 2 else if (cs "-").isSuffixOf (t.drop 4) then (t.length : Int) - 1 else t.length := by
      unfold commentEnd; rw [h4]
    by_cases d1 : (cs "--!").isSuffixOf (t.drop 4) = true
    · exact key (cs "--!") (by decide) d1 (by rw [hce, if_pos d1]; rfl)
    by_cases d2 : (cs "--").isSuffixOf (t.drop 4) = true
    · exact key (cs "--") (by decide) d2 (by rw [hce, if_neg d1, if_pos d2]; rfl)
    by_cases d3 : (cs "-").isSuffixOf (t.drop 4) = true
    · exact key (cs "-") (by decide) d3 (by rw [hce, if_neg d1, if_neg d2, if_pos d3]; rfl)
    · exact key [] (by decide) (List.isSuffixOf_iff_suffix.2 (List.nil_suffix)) (by rw [hce, if_neg d1, if_neg d2, if_neg d3]; simp)
  rw [if_neg c5]
  by_cases c6 : startsAt t (cs "<![CDATA[") 0 = true ∧ C.support = true
  · rw [if_pos c6]
    refine .inl ⟨ne _ (by decide) c6.1, .inl ⟨_, rfl, ?_⟩⟩
    have h := split_at (prefix_starts c6.1 (q := cs "<![") (by decide))
    have := Says.unknown (C := C) (t.drop 3) [] (.inr rfl)
    rw [List.append_nil] at this
    have e : cs "<![" ++ t.drop 3 = t := h.symm
    rw [e] at this; exact this
  rw [if_neg c6]
  have bang : startsAt t (cs "<!") 0 = true → ∀ ev : T → Ev, (∀ d, Says C (cs "<!" ++ d ++ []) (ev d)) → Says C t (ev (t.drop 2)) := by
    intro c8 ev hev
    have h := split_at c8
    have := hev (t.drop 2)
    rw [List.append_nil] at this
    have e : cs "<!" ++ t.drop 2 = t := h.symm
    rw [e] at this; exact this
  unfold openTok at ho
  rw [if_neg c1, if_neg c2, if_neg c5] at ho
  by_cases c9 : startsAt t (cs "<?") 0 = true
  · have h := split_at c9
    have hcons : ∃ r, t = 60 :: 63 :: r := ⟨_, h⟩
    obtain ⟨r, hr⟩ := hcons
    have c8 : ¬ startsAt t (cs "<!") 0 = true := by
      intro h8; have h8 := split_at h8; rw [hr] at h8; simp [cs] at h8
    have c7 : lower (sl t 0 9) ≠ cs "<!doctype" := by
      have e : ∃ r', sl t 0 9 = 60 :: 63 :: r' := by
        rw [hr]; unfold sl; rw [clamp_of (by omega), clamp_of (by omega)]
        have e9 : min ((9 : Int)).toNat (60 :: 63 :: r).length = min 7 r.length + 2 := by simp only [List.length_cons]; omega
        rw [e9]; exact ⟨r.take (min 7 r.length), by simp⟩
      obtain ⟨r', e⟩ := e
      obtain ⟨q, hq⟩ := lower_pi r'
      rw [e, ← hq]; intro h; simp [cs] at h
    rw [if_neg c7, if_neg c8]
    refine .inl ⟨ne _ (by decide) c9, .inl ⟨_, rfl, ?_⟩⟩
    have := Says.pi (C := C) (t.drop 2) [] (.inr rfl)
    rw [List.append_nil] at this
    have e : cs "<?" ++ t.drop 2 = t := h.symm
    rw [e] at this; exact this
  · rw [if_neg c9] at ho
    have c8 : startsAt t (cs "<!") 0 = true := by
      split at ho
      · assumption
      · cases ho
    split
    · exact .inl ⟨ne _ (by decide) c8, .inl ⟨_, rfl, bang c8 _ fun d => .decl _ _ (.inr rfl)⟩⟩
    · exact .inl ⟨ne _ (by decide) c8, .inl ⟨_, rfl, bang c8 _ fun d => .bogus _ _ _ (.inl rfl) (.inr rfl)⟩⟩

theorem markTok_says {e : Bool} (h0 : startsAt t (cs "<") 0 = true) (h : markTok C e md t = .eat k evs md') :
    0 < k ∧ k ≤ t.length ∧ (Good C ⟨t.take k, evs⟩ ∨ (e = true ∧ k = t.length ∧ evs = [] ∧ TagOpen t)) := by
  have hl : 1 ≤ t.length := starts_len h0
  unfold markTok at h
  split at h
  · rename_i ho
    split at h
    · rename_i he
      cases h
      refine ⟨by omega, Nat.le_refl _, ?_⟩
      rw [List.take_length]
      rcases unfinished_says _ ho with h | h
      · exact .inl h
      · exact .inr ⟨he, rfl, h.1, h.2⟩
    · cases h
  · rename_i x hx ho
    subst h
    have key : ∀ {p q : Prop}, (0 < k ∧ k ≤ t.length ∧ p) → 0 < k ∧ k ≤ t.length ∧ (p ∨ q) := fun h => ⟨h.1, h.2.1, .inl h.2.2⟩
    unfold openTok at ho
    split at ho
    · rename_i c; exact key (startTok_says c (Option.some.inj ho))
    · split at ho
      · rename_i c; exact key (endTok_says c (Option.some.inj ho))
      · split at ho
        · rename_i c; exact key (commentTok_says c (Option.some.inj ho))
        · split at ho
          · rename_i c; exact key (piTok_says c (Option.some.inj ho))
          · split at ho
            · rename_i c; exact key (declTok_says c (Option.some.inj ho))
            · cases ho
  · split at h
    · cases h
      refine ⟨by omega, hl, .inl ⟨nonempty_take (by omega) hl, .inl ⟨_, rfl, ?_⟩⟩⟩
      have : t.take 1 = cs "<" := starts_take h0
      rw [this]; exact .data _
    · cases h

theorem semi_text {k : Nat} (h1 : 1 ≤ k) (hk : k ≤ t.length) : ∃ e, (e = cs ";" ∨ e = []) ∧ t.take (semiEnd t k).toNat = t.take (k - 1) ++ e := by
  unfold semiEnd
  have hc : (k : Int) - 1 = ((k - 1 : Nat) : Int) := by omega
  split
  · rename_i h
    refine ⟨_, .inl rfl, ?_⟩
    unfold startsAt at h
    rw [hc, slFrom_nat _ _ (by omega)] at h
    have := (List.prefix_iff_eq_take.1 (List.isPrefixOf_iff_prefix.1 h))
    have h2 : (t.drop (k - 1)).take 1 = cs ";" := this.symm
    have e : ((k : Int)).toNat = (k - 1) + 1 := by omega
    rw [e, List.take_add, h2]
  · exact ⟨_, .inr rfl, by rw [List.append_nil, hc]; rfl⟩

theorem charTok_says {e : Bool} (h0 : startsAt t (cs "&#") 0 = true) (h : charTok e md t = .eat k evs md') : 0 < k ∧ k ≤ t.length ∧ Good C ⟨t.take k, evs⟩ := by
  have hl : 2 ≤ t.length := starts_len h0
  have h2 : t.take 2 = cs "&#" := starts_take h0
  unfold charTok at h
  split at h
  · rename_i m hm
    have hb := rmatch_bounds hm; have hl1 : charrefRx.least = 4 := rfl
    obtain ⟨_, k2, k3, k4⟩ := semi_drop (raw := t) (j := 0) (k := m.stop) (Nat.zero_le _) (by omega)
    rw [List.drop_zero] at k2 k3 k4
    obtain ⟨q, hq, ht⟩ := semi_text (t := t) (k := m.stop) (by omega) (by omega)
    cases h
    refine ⟨by omega, by omega, nonempty_take (by omega) (by omega), .inl ⟨_, rfl, ?_⟩⟩
    simp only []
    rw [ht]
    have e1 : sl t 0 (m.stop : Int) = t.take m.stop := by
      have := sl_eq (t := t) (a := 0) (b := m.stop) (by omega) (by omega); simpa using this
    have e2 : sl (t.take m.stop) 2 (-1) = (t.take (m.stop - 1)).drop 2 := by
      unfold sl
      have a1 : clamp (t.take m.stop).length 2 = 2 := by rw [clamp_of (by omega), List.length_take]; omega
      have a2 : clamp (t.take m.stop).length (-1) = m.stop - 1 := by unfold clamp; rw [if_pos (by omega), List.length_take]; omega
      rw [a1, a2, List.take_take]; congr 2; omega
    rw [e1, e2]
    have e3 : t.take (m.stop - 1) = cs "&#" ++ (t.take (m.stop - 1)).drop 2 := by
      conv => lhs; rw [← List.take_append_drop 2 (t.take (m.stop - 1))]
      rw [List.take_take, ← h2]; congr 2; omega
    have := Says.charref (C := C) ((t.take (m.stop - 1)).drop 2) q hq
    rw [← e3] at this; exact this
  · split at h
    · split at h
      · cases h
        refine ⟨by omega, Nat.le_refl _, fun h => by simp only [List.take_length] at h; rw [h] at hl; simp at hl, .inl ⟨_, rfl, ?_⟩⟩
        have := Says.charref (C := C) (t.drop 2) [] (.inr rfl)
        have e : cs "&#" ++ t.drop 2 = t := (split_at h0).symm
        rw [List.append_nil, e] at this
        simpa using this
      · cases h
    · split at h
      · cases h
        exact ⟨by omega, hl, nonempty_take (by omega) hl, .inl ⟨_, rfl, by simp only []; rw [h2]; exact .data _⟩⟩
      · cases h

theorem entTok_says {e : Bool} (h0 : startsAt t (cs "&") 0 = true) (h : entTok e md t = .eat k evs md') : 0 < k ∧ k ≤ t.length ∧ Good C ⟨t.take k, evs⟩ := by
  have hl : 1 ≤ t.length := starts_len h0
  have h1 : t.take 1 = cs "&" := starts_take h0
  unfold entTok at h
  split at h
  · rename_i m hm
    have hb := rmatch_bounds hm; have hl1 : entityrefRx.least = 3 := rfl
    obtain ⟨_, k2, k3, k4⟩ := semi_drop (raw := t) (j := 0) (k := m.stop) (Nat.zero_le _) (by omega)
    rw [List.drop_zero] at k2 k3 k4
    obtain ⟨q, hq, ht⟩ := semi_text (t := t) (k := m.stop) (by omega) (by omega)
    obtain ⟨n, n1, n2, n3⟩ := entity_name hm
    cases h
    refine ⟨by omega, by omega, nonempty_take (by omega) (by omega), .inl ⟨_, rfl, ?_⟩⟩
    simp only []
    rw [ht, n2, n1]; exact .entityref _ _ hq
  · split at h
    · split at h
      · cases h
        refine ⟨by omega, Nat.le_refl _, fun h => by simp only [List.take_length] at h; rw [h] at hl; simp at hl, .inl ⟨_, rfl, ?_⟩⟩
        have := Says.entityref (C := C) (t.drop 1) [] (.inr rfl)
        have e : cs "&" ++ t.drop 1 = t := (split_at h0).symm
        rw [List.append_nil, e] at this
        simpa using this
      · cases h
    · split at h
      · cases h
        exact ⟨by omega, hl, nonempty_take (by omega) hl, .inl ⟨_, rfl, by simp only []; rw [h1]; exact .data _⟩⟩
      · cases h

/-! ### All the pieces -/

/-- Only the last piece, and only at the end of the input, can be a tag without a call. -/
def Pieces (C : Cfg) (e : Bool) (l : List Seg) : Prop :=
  (∀ s ∈ l, Good C s) ∨ ∃ a s, e = true ∧ l = a ++ [s] ∧ (∀ s ∈ a, Good C s) ∧ s.evs = [] ∧ TagOpen s.text

theorem Pieces.cons {e : Bool} {a l : List Seg} (h : ∀ s ∈ a, Good C s) (hl : Pieces C e l) : Pieces C e (a ++ l) := by
  rcases hl with hl | ⟨b, s, he, rfl, hb, h1, h2⟩
  · exact .inl fun s hs => (List.mem_append.1 hs).elim (h s) (hl s)
  · exact .inr ⟨a ++ b, s, he, by rw [List.append_assoc], fun s hs => (List.mem_append.1 hs).elim (h s) (hb s), h1, h2⟩

theorem data_good {s : Seg} (h : dataSeg C md t = .ok s) (ht : t ≠ []) : Good C s := by
  unfold dataSeg at h
  split at h
  · rename_i c
    cases hu : Html.unescape t with
    | error x => rw [hu] at h; cases h
    | ok u => rw [hu] at h; cases h; exact ⟨ht, .inl ⟨_, rfl, .refs _ _ c.1 hu⟩⟩
  · cases h; exact ⟨ht, .inl ⟨_, rfl, .data _⟩⟩

theorem pass_says {e : Bool} {segs : List Seg} {r : T} {more : Bool} (ht : t ≠ []) (h : pass C e md t = .ok (segs, md', r, more)) :
    (∀ s ∈ segs, Good C s) ∨ (r = [] ∧ Pieces C e segs) := by
  unfold pass at h
  split at h
  · cases h; exact .inl nofun
  · rename_i j hj
    -- the data
    have hd : ∀ d, (if j = 0 then .ok [] else (dataSeg C md (t.take j)).map fun d => [d] : Py (List Seg)) = .ok d → ∀ s ∈ d, Good C s := by
      intro d hd s hs
      split at hd
      · cases hd; cases hs
      · rename_i hj0
        cases h1 : dataSeg C md (t.take j) with
        | error x => rw [h1] at hd; cases hd
        | ok x =>
          rw [h1] at hd; cases hd
          rw [List.mem_singleton] at hs; subst hs
          refine data_good h1 fun h => ?_
          have := congrArg List.length h
          have hp := List.length_pos_iff.2 ht
          rw [List.length_take] at this; simp only [List.length_nil] at this; omega
    cases h1 : (if j = 0 then .ok [] else (dataSeg C md (t.take j)).map fun d => [d] : Py (List Seg)) with
    | error x => rw [h1] at h; cases h
    | ok d =>
      rw [h1] at h
      have hd := hd d h1
      simp only [] at h
      split at h
      · cases h; exact .inl hd
      · split at h
        · cases h; exact .inl hd
        · cases h
        · rename_i k evs md2 hk
          cases h
          unfold thing at hk
          have fin : ∀ {q : Prop}, (0 < k ∧ k ≤ (t.drop j).length ∧ Good C ⟨(t.drop j).take k, evs⟩) → (∀ s ∈ d ++ [⟨(t.drop j).take k, evs⟩], Good C s) ∨ q := fun h => .inl fun s hs => by
            rcases List.mem_append.1 hs with h1 | h1
            · exact hd s h1
            · rw [List.mem_singleton] at h1; subst h1; exact h.2.2
          split at hk
          · rename_i h0
            rcases markTok_says h0 hk with ⟨k1, k2, k3 | ⟨k3, k4, k5, k6⟩⟩
            · exact fin ⟨k1, k2, k3⟩
            · refine .inr ⟨by rw [k4]; exact List.drop_length, .inr ⟨d, _, k3, rfl, hd, k5, ?_⟩⟩
              simp only []; rw [k4, List.take_length]; exact k6
          · split at hk
            · rename_i h0; exact fin (charTok_says h0 hk)
            · split at hk
              · rename_i h0; exact fin (entTok_says h0 hk)
              · cases hk

theorem passes_says {e : Bool} : ∀ (n : Nat) (md : Md) (t : T) (segs : List Seg) (md' : Md) (r : T), passes C e n md t = .ok (segs, md', r) →
    (∀ s ∈ segs, Good C s) ∨ (r = [] ∧ Pieces C e segs)
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, md, t, segs, md', r, h => by
    rw [passes] at h
    split at h
    · cases h; exact .inl nofun
    · rename_i ht
      split at h
      · cases h
      · rename_i hp; cases h; exact pass_says ht hp
      · rename_i s1 md1 r1 hp
        split at h
        · cases h
        · rename_i segs' q hq
          have h1 := pass_says ht hp
          cases h
          rcases h1 with h1 | ⟨rfl, h1⟩
          · rcases passes_says n _ _ _ _ _ hq with h2 | ⟨h2, h3⟩
            · exact .inl fun s hs => (List.mem_append.1 hs).elim (h1 s) (h2 s)
            · exact .inr ⟨h2, h3.cons h1⟩
          · cases n with
            | zero => cases hq
            | succ n => rw [passes, if_pos rfl] at hq; cases hq; exact .inr ⟨rfl, by rw [List.append_nil]; exact h1⟩

theorem go_says {e : Bool} {segs : List Seg} {r : T} (h : go C e md t = .ok (segs, md', r)) : Pieces C e segs := by
  unfold go at h
  split at h
  · cases h
  · rename_i s1 md1 r1 hp
    have h1 := passes_says _ _ _ _ _ _ hp
    split at h
    · rename_i c
      split at h
      · cases h
      · rename_i d hd
        cases h
        rcases h1 with h1 | ⟨h1, _⟩
        · exact Pieces.cons h1 (.inl fun s hs => by rw [List.mem_singleton] at hs; subst hs; exact data_good hd c.2)
        · exact absurd h1 c.2
    · cases h; exact h1.elim .inl (·.2)

theorem feedAll_says : ∀ (ds : List T) (q : Q) (segs : List Seg), feedAll C q ds = .ok segs → Pieces C true segs
  | [], q, segs, h => by
    rw [feedAll] at h; unfold closeQ at h
    cases hg : go C true q.md (q.raw ++ q.pend) with
    | error x => rw [hg] at h; cases h
    | ok x => rw [hg] at h; cases h; exact go_says (segs := x.1) (md' := x.2.1) (r := x.2.2) hg
  | d :: ds, q, segs, h => by
    rw [feedAll] at h
    split at h
    · cases h
    · rename_i s1 q1 hf
      cases h2 : feedAll C q1 ds with
      | error x => rw [h2] at h; cases h
      | ok s2 =>
        rw [h2] at h; cases h
        refine Pieces.cons ?_ (feedAll_says ds _ _ h2)
        unfold feedQ at hf
        split at hf
        · cases hf; exact nofun
        · split at hf
          · cases hf
          · rename_i hg
            cases hf
            rcases go_says hg with h | ⟨_, _, h, _⟩
            · exact h
            · cases h

end PyLean.TextLibs.Hp
