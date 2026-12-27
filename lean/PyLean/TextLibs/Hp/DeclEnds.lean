import PyLean.TextLibs.Hp.Doctype

/-! `parse_declaration` ends on any text, for both classes and any handlers. -/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type}

/-- The methods that `parse_declaration` needs, as both classes have them. -/
structure Whole (H : Handlers U) (S : Meths U) : Prop extends Plain S where
  subset : ∀ (i d : Int) (s : PS U), 0 ≤ i → i ≤ s.rawdata.length → Post (S.doctypeSubset i d) s fun k s' => s' = s ∧ (k = -1 ∨ (i ≤ k ∧ k ≤ s.rawdata.length))
  comments : ∀ (i : Int) (s : PS U), 0 ≤ i → Post (S.parseComment i true) s fun k _ => Behind i k
  marked : S.parseMarkedSection = fun i => parseMarkedSectionB { mid2 H with parseComment := S.parseComment } i true
  decl : S.handleDecl = H.decl
  unknown : S.unknownDecl = H.unknown

theorem marked_post {H : Handlers U} (hf : H.Fair) (S : Meths U) (hS : Plain S) (hu : S.unknownDecl = H.unknown) (i : Int) (b : Bool) (s : PS U) (h0 : 0 ≤ i) :
    Post (parseMarkedSectionB S i b) s fun k _ => Behind i k := by
  unfold parseMarkedSectionB
  rw [post_bind, post_get]
  by_cases h1 : sl s.rawdata i (i + 3) ≠ cs "<!["
  · rw [if_pos h1]; posts []
  rw [if_neg h1, post_bind]
  have hi : i < s.rawdata.length := lt_of_sl h0 (by simpa using h1) (by decide)
  refine (hS.scan (i + 3) i s (by omega)).mono fun r s1 hr => ?_
  obtain ⟨rfl, hr⟩ := hr
  by_cases h2 : r.2 < 0
  · rw [if_pos h2]; exact .inl (by show r.2 = -1; omega)
  rw [if_neg h2]
  have fin : ∀ p : Rx, Post (match rsearch p s1.rawdata (i + 3) with
      | none => return -1
      | some m => do
        if b then S.unknownDecl (sl s1.rawdata (i + 3) m.start)
        return (m.stop : Int) : M U Int) s1 fun k _ => Behind i k := by
    intro p
    cases h : rsearch p s1.rawdata (i + 3) with
    | none => exact .inl rfl
    | some m =>
      have hb := rsearch_bounds h
      have : Behind i m.stop := .inr (by omega)
      posts []
      split
      · rw [hu]; exact post_true (hf.unknown _ _) fun _ _ => this
      · exact this
  rw [post_ite]
  split
  · exact fin _
  · rw [post_ite]
    split
    · exact fin _
    · posts []

theorem declaration_post {H : Handlers U} (hf : H.Fair) {S : Meths U} (hS : Whole H S) (i : Int) (s : PS U) (h0 : 0 ≤ i) :
    Post (parseDeclaration S (enough s) i) s fun k _ => Behind i k := by
  unfold parseDeclaration
  rw [post_bind, post_get]
  dsimp only
  by_cases h1 : sl s.rawdata i (i + 2) ≠ cs "<!"
  · rw [if_pos h1]; posts []
  rw [if_neg h1]
  have hi : i < s.rawdata.length := lt_of_sl h0 (by simpa using h1) (by decide)
  by_cases h2 : sl s.rawdata (i + 2) (i + 2 + 1) = cs ">"
  · rw [if_pos h2]; exact .inr (by show i < i + 2 + 1; omega)
  rw [if_neg h2]
  by_cases h3 : sl s.rawdata (i + 2) (i + 2 + 1) = cs "-" ∨ sl s.rawdata (i + 2) (i + 2 + 1) = []
  · rw [if_pos h3]; exact .inl rfl
  rw [if_neg h3]
  by_cases h4 : sl s.rawdata (i + 2) (i + 2 + 2) = cs "--"
  · rw [if_pos h4]; exact hS.comments i s h0
  rw [if_neg h4]
  cases hc : at? s.rawdata (i + 2) with
  | none => dsimp only; rw [post_raise]; simp
  | some c =>
    dsimp only
    by_cases h5 : c = 91
    · rw [if_pos h5, hS.marked]
      exact marked_post hf { mid2 H with parseComment := S.parseComment } ⟨rfl, fun i d s h0 => scan_post rfl i d s h0, hS.comment⟩ rfl i true s h0
    rw [if_neg h5, post_bind]
    refine (hS.scan (i + 2) i s (by omega)).mono fun r s1 hr => ?_
    obtain ⟨rfl, hr⟩ := hr
    by_cases h6 : r.2 < 0
    · rw [if_pos h6]; exact .inl (by show r.2 = -1; omega)
    rw [if_neg h6]
    have loop : ∀ s' : PS U, s'.rawdata = s1.rawdata → Post (whileX (declPass S s1.rawdata r.1 i) (enough s1) r.2) s' fun k _ => Behind i k := by
      intro s' hs'
      refine post_while (fun j s2 => s2 = s' ∧ i < j ∧ j ≤ s1.rawdata.length) (fun j => ((s1.rawdata.length : Int) - j).toNat) (fun j s2 hj => ?_) _ _ _
        ⟨rfl, by omega, by omega⟩ (by unfold enough; omega)
      obtain ⟨rfl, j1, j2⟩ := hj
      unfold declPass
      by_cases a1 : j < s1.rawdata.length
      case neg => rw [if_neg a1]; exact .inl rfl
      rw [if_pos a1]
      cases hx : at? s1.rawdata j with
      | none => dsimp only; rw [post_raise]; simp
      | some c =>
        dsimp only
        have next : ∀ (k : Int) (s3 : PS U), s3 = s2 → (k = -1 ∨ (j < k ∧ k ≤ s1.rawdata.length)) → Post (if k < 0 then return .inr k else return .inl k : M U (Int ⊕ Int)) s3
            fun r s' => match r with
              | .inl b' => (s' = s2 ∧ i < b' ∧ b' ≤ s1.rawdata.length) ∧ ((s1.rawdata.length : Int) - b').toNat < ((s1.rawdata.length : Int) - j).toNat
              | .inr a => Behind i a := by
          intro k s3 h3 hk
          rw [post_ite]
          split
          · exact .inl (by omega)
          · exact ⟨⟨h3, by omega, by omega⟩, by omega⟩
        by_cases b1 : c = 62
        · rw [if_pos b1]
          posts []
          split
          · rw [hS.decl]; exact post_true (hf.decl _ _) fun _ _ => .inr (by omega)
          · rw [hS.unknown]; exact post_true (hf.unknown _ _) fun _ _ => .inr (by omega)
        rw [if_neg b1]
        by_cases b2 : quoteCh c = true
        · rw [if_pos b2]
          cases hm : rmatch declstringRx s1.rawdata j with
          | none => exact .inl rfl
          | some m => exact (next m.stop s2 rfl (.inr (string_post (by omega) hm))).mono fun r _ h => by cases r <;> exact h
        rw [if_neg b2]
        by_cases b3 : isAlpha c = true
        · rw [if_pos b3, post_bind]
          exact (hS.scan j i s2 (by omega)).mono fun q s3 hq => next q.2 s3 hq.1 (by have := hq.2; rw [hs'] at this; omega) |>.mono fun r _ h => by cases r <;> exact h
        rw [if_neg b3, post_bind, post_get]
        by_cases b4 : s2.otherchars.contains c = true
        · rw [if_pos b4]; exact (next (j + 1) s2 rfl (.inr (by omega))).mono fun r _ h => by cases r <;> exact h
        rw [if_neg b4]
        by_cases b5 : c = 91
        · rw [if_pos b5]
          by_cases b6 : r.1 = some (cs "doctype")
          · rw [if_pos b6, post_bind]
            exact (hS.subset (j + 1) i s2 (by omega) (by rw [hs']; omega)).mono fun q s3 hq => next q s3 hq.1 (by have := hq.2; rw [hs'] at this; omega) |>.mono fun r _ h => by cases r <;> exact h
          · rw [if_neg b6, post_ite]; split <;> posts []
        · rw [if_neg b5]; posts []
    by_cases h7 : r.1 = some (cs "doctype")
    · rw [if_pos h7, post_bind, post_put]; exact loop _ rfl
    · rw [if_neg h7]; exact loop _ rfl

theorem whole_html {H : Handlers U} (hf : H.Fair) : Whole H (html H) where
  toPlain := ⟨(plain_html H).upd, (plain_html H).scan, (plain_html H).comment⟩
  subset := fun i d s h0 hi => subset_post (plain_html H) rfl rfl rfl rfl i d s h0 hi
  comments := fun i s h0 => comment_post hf i h0 true s
  marked := rfl
  decl := rfl
  unknown := rfl

theorem whole_base {H : Handlers U} (hf : H.Fair) : Whole H (base H) where
  toPlain := ⟨(plain_base H).upd, (plain_base H).scan, (plain_base H).comment⟩
  subset := fun i d s h0 hi => subset_post (plain_base H) rfl rfl rfl rfl i d s h0 hi
  comments := fun i s h0 => by
    show Post (parseCommentB (leaf H) i true) s _
    unfold parseCommentB
    posts []
    split
    · trivial
    · rename_i hs
      have hi : i < s.rawdata.length := lt_of_sl h0 (by simpa using hs) (by decide)
      cases h2 : rsearch commentcloseRx s.rawdata (i + 4) with
      | some m =>
        have hb := rsearch_bounds h2
        posts []
        exact post_true (hf.comment _ _) fun _ _ => .inr (by omega)
      | none => exact .inl rfl
  marked := rfl
  decl := rfl
  unknown := rfl
end

end PyLean.TextLibs.Hp
