import PyLean.TextLibs.Hp.Ends

/-!
The scanners of a declaration, on any text: every loop ends; the result is `-1` or a position behind the one they began at and inside the text; and
nothing of the parser is changed, unless an AssertionError is raised.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type}

/-- What a scanner from `i` gives: the state as it was, and `-1` or a position behind `i`, at most the end. -/
def EndOf (s : PS U) (i : Int) (k : Int) (s' : PS U) : Prop := s' = s ∧ (k = -1 ∨ (i < k ∧ k ≤ s.rawdata.length))

/-- `self` keeps `updatepos` and `_scan_name`, and its `parse_comment` without a report is such a scanner: true of `HTMLParser` and of a subclass of
`ParserBase` that does not replace them. -/
structure Plain (S : Meths U) : Prop where
  upd : S.updatepos = updateposB
  scan : ∀ (i d : Int) (s : PS U), 0 ≤ i → Post (S.scanName i d) s fun r s' => EndOf s i r.2 s'
  comment : ∀ (i : Int) (s : PS U), 0 ≤ i → Post (S.parseComment i false) s fun k s' => EndOf s i k s'

theorem upd_fail {S : Meths U} (hS : Plain S) {α : Type} (a b : Int) (m : String) (s : PS U) (Q : α → PS U → Prop) :
    Post (S.updatepos a b) s fun _ s => Post (assertErr m : M U α) s Q := by
  rw [hS.upd]; exact (updatepos_post a b s).mono fun _ _ _ => by posts []

theorem scan_post {S : Meths U} (hu : S.updatepos = updateposB) (i d : Int) (s : PS U) (h0 : 0 ≤ i) :
    Post (scanNameB S i d) s fun r s' => EndOf s i r.2 s' := by
  unfold scanNameB EndOf
  posts []
  split
  · simp
  · cases h : rmatch declnameRx s.rawdata i with
    | none =>
      posts []
      rw [hu]; exact (updatepos_post _ _ s).mono fun _ _ _ => trivial
    | some m =>
      have hb := rmatch_bounds h
      have hl : declnameRx.least = 1 := rfl
      posts []
      split
      · simp
      · exact ⟨by trivial, .inr ⟨by omega, by omega⟩⟩

theorem lt_of_char {t : T} {j : Int} (h0 : 0 ≤ j) (h : sl t j (j + 1) ≠ []) : j < t.length := lt_of_sl h0 rfl h

theorem findGo_mem (c : Nat) : ∀ (t : T) (k : Nat), t.contains c = true → ∃ j, findGo [c] k t = some j
  | [], _, h => by simp at h
  | a :: t, k, h => by
    rw [findGo]
    by_cases ha : c = a
    · subst ha; exact ⟨k, by simp [List.isPrefixOf]⟩
    · have : ([c].isPrefixOf (a :: t)) = false := by simp [List.isPrefixOf, ha]
      rw [this]
      simp only [Bool.false_eq_true, if_false]
      exact findGo_mem c t (k + 1) (by simpa [ha] using h)
theorem find_mem {t : T} {c : Nat} {i : Int} (_ : 0 ≤ i) (h : (slFrom t i).contains c = true) : find t [c] i ≠ -1 := by
  obtain ⟨j, hj⟩ := findGo_mem c _ (clamp t.length i) h
  unfold find; rw [hj]; simp only []; omega

theorem string_post {raw : T} {j : Int} {m : Mt} (h0 : 0 ≤ j) (h : rmatch declstringRx raw j = some m) : j < m.stop ∧ (m.stop : Int) ≤ raw.length := by
  have hb := rmatch_bounds h
  have hl : declstringRx.least = 2 := rfl
  omega

theorem skipSlice_post (raw : T) : ∀ (n : Nat) (j : Int), 0 ≤ j → j ≤ raw.length → j ≤ skipSlice raw n j ∧ skipSlice raw n j ≤ raw.length
  | 0, j, _, h => ⟨Int.le_refl _, h⟩
  | n + 1, j, h0, h => by
    rw [skipSlice]
    split
    · rename_i hs
      have := lt_of_char h0 (by intro h1; rw [h1] at hs; cases hs)
      have ih := skipSlice_post raw n (j + 1) (by omega) (by omega)
      omega
    · omega

theorem skipWs_post (raw : T) : ∀ (n : Nat) (j : Int), j ≤ skipWs raw n j
  | 0, _ => Int.le_refl _
  | n + 1, j => by
    rw [skipWs]; split
    · have := skipWs_post raw n (j + 1); omega
    · omega

theorem element_post {S : Meths U} (hS : Plain S) (i d : Int) (s : PS U) (h0 : 0 ≤ i) : Post (doctypeElementB S i d) s fun k s' => EndOf s i k s' := by
  unfold doctypeElementB
  posts []
  refine (hS.scan i d s h0).mono fun r s1 hr => ?_
  unfold EndOf at hr ⊢
  obtain ⟨rfl, hr⟩ := hr
  split
  · simp
  · split
    · have hb := find_bounds (t := s1.rawdata) (p := [62]) (i := r.2) (by omega)
      simp only [List.length_cons, List.length_nil] at hb
      rename_i h1 h2
      have := find_mem (i := r.2) (by omega) h2
      exact ⟨by trivial, by omega⟩
    · simp

/-- One token. -/
theorem token_post {S : Meths U} (hS : Plain S) (raw : T) (d j : Int) (s : PS U) (hr : s.rawdata = raw) (h0 : 0 ≤ j) :
    Post (tokenPass S raw (sl raw j (j + 1)) d j) s fun r s' => s' = s ∧ match r with
      | .inl k => j < k ∧ k ≤ raw.length
      | .inr k => k = -1 ∨ (j < k ∧ k ≤ raw.length) := by
  unfold tokenPass
  posts []
  split
  · simp
  · rename_i hc
    have hj := lt_of_char h0 hc
    split
    · exact ⟨by trivial, .inr (by omega)⟩
    · split
      · cases h : rmatch declstringRx raw j with
        | none => exact ⟨by trivial, .inl (by trivial)⟩
        | some m => exact ⟨by trivial, string_post h0 h⟩
      · refine (hS.scan j d s h0).mono fun r s1 h1 => ?_
        unfold EndOf at h1; rw [hr] at h1
        split
        · exact ⟨h1.1, h1.2⟩
        · exact ⟨h1.1, by omega⟩

/-- A loop of such passes. -/
theorem loop_post {pass : Int → M U (Int ⊕ Int)} (s : PS U) (i : Int)
    (h : ∀ j, 0 ≤ j → Post (pass j) s fun r s' => s' = s ∧ match r with
      | .inl k => j < k ∧ k ≤ s.rawdata.length
      | .inr k => k = -1 ∨ (j ≤ k ∧ k ≤ s.rawdata.length)) (n : Nat) (j : Int) (h0 : 0 ≤ j) (hi : i < j) (hl : j ≤ s.rawdata.length) (hn : s.rawdata.length + 1 < n) :
    Post (whileX pass n j) s fun k s' => EndOf s i k s' := by
  refine post_while (fun j s' => s' = s ∧ 0 ≤ j ∧ i < j ∧ j ≤ s.rawdata.length) (fun j => ((s.rawdata.length : Int) - j).toNat) (fun j s1 hj => ?_) n j s ⟨rfl, h0, hi, hl⟩ (by omega)
  obtain ⟨rfl, h1, h2, h3⟩ := hj
  refine (h j h1).mono fun r s2 hr => ?_
  cases r with
  | inl k => simp only [] at hr; exact ⟨⟨hr.1, by omega, by omega, hr.2.2⟩, by omega⟩
  | inr k => simp only [] at hr; exact ⟨hr.1, by omega⟩

theorem notation_post {S : Meths U} (hS : Plain S) (i d : Int) (s : PS U) (h0 : 0 ≤ i) :
    Post (doctypeNotationB S (enough s) i d) s fun k s' => EndOf s i k s' := by
  unfold doctypeNotationB
  posts []
  refine (hS.scan i d s h0).mono fun r s1 hr => ?_
  obtain ⟨rfl, hr⟩ := hr
  split
  · exact ⟨by trivial, hr⟩
  · refine loop_post s1 i (fun j hj => (token_post hS _ d j s1 rfl hj).mono fun r s2 h => ?_) _ _ (by omega) (by omega) (by omega) (by unfold enough; omega)
    refine ⟨h.1, ?_⟩
    cases r <;> simp only [] at h ⊢ <;> omega

theorem entity_post {S : Meths U} (hS : Plain S) (i d : Int) (s : PS U) (h0 : 0 ≤ i) :
    Post (doctypeEntityB S (enough s) i d) s fun k s' => EndOf s i k s' := by
  have rest : ∀ j : Int, i ≤ j → Post (S.scanName j d) s fun r s' => if r.2 < 0 then EndOf s i r.2 s'
      else Post (whileX (fun j => get (·.rawdata) >>= fun now => tokenPass S s.rawdata (sl now j (j + 1)) d j) (enough s) r.2) s' fun k s' => EndOf s i k s' := by
    intro j hj
    refine (hS.scan j d s (by omega)).mono fun r s1 hr => ?_
    obtain ⟨rfl, hr⟩ := hr
    split
    · exact ⟨by trivial, by omega⟩
    · refine loop_post s1 i (fun j hj => ?_) _ _ (by omega) (by omega) (by omega) (by unfold enough; omega)
      rw [post_bind, post_get]
      refine (token_post hS _ d j s1 rfl hj).mono fun r s2 h => ?_
      refine ⟨h.1, ?_⟩
      cases r <;> simp only [] at h ⊢ <;> omega
  unfold doctypeEntityB
  posts []
  split
  · rename_i hs
    have hi := lt_of_char h0 (by rw [hs]; decide)
    split
    · exact ⟨by trivial, .inl (by trivial)⟩
    · exact rest _ (by have := skipSlice_post s.rawdata (s.rawdata.length + 1) (i + 1) (by omega) (by omega); omega)
  · exact rest i (Int.le_refl _)

theorem attlist_post {S : Meths U} (hS : Plain S) (i d : Int) (s : PS U) (h0 : 0 ≤ i) :
    Post (doctypeAttlistB S (enough s) i d) s fun k s' => EndOf s i k s' := by
  unfold doctypeAttlistB
  posts []
  refine (hS.scan i d s h0).mono fun r s1 hr => ?_
  obtain ⟨rfl, hr⟩ := hr
  split
  · exact ⟨by trivial, .inl (by trivial)⟩
  · rename_i hc
    have hr0 : 0 ≤ r.2 := by
      rcases hr with h | h
      · refine absurd ?_ hc
        rw [h]; unfold sl
        exact List.drop_eq_nil_of_le (by rw [List.length_take]; unfold clamp; simp)
      · omega
    have hj := lt_of_char hr0 hc
    split
    · exact ⟨by trivial, .inr (by omega)⟩
    · refine loop_post s1 i (fun j hj => ?_) _ _ hr0 (by omega) (by omega) (by unfold enough; omega)
      have ok : ∀ (k : Int), (k = -1 ∨ (j < k ∧ k ≤ s1.rawdata.length)) → (k = -1 ∨ (j ≤ k ∧ k ≤ s1.rawdata.length)) := by intro k h; omega
      have last : ∀ (k : Int), j < k → k < s1.rawdata.length → ∀ c : T, Post (if c = cs ">" then (return .inr (k + 1) : M U (Int ⊕ Int)) else return .inl k) s1
          fun r s' => s' = s1 ∧ match r with
            | .inl k => j < k ∧ k ≤ s1.rawdata.length
            | .inr k => k = -1 ∨ (j ≤ k ∧ k ≤ s1.rawdata.length) := by
        intro k h1 h2 c; posts []; split
        · exact ⟨by trivial, .inr (by omega)⟩
        · exact ⟨by trivial, by omega⟩
      have hash : ∀ (k : Int), j < k → k < s1.rawdata.length → ∀ c : T, Post (do
          if c = cs "#" then
            if slFrom s1.rawdata k = cs "#" then return .inr (-1)
            else
              let r ← S.scanName (k + 1) d
              if r.2 < 0 then return .inr r.2
              else if sl s1.rawdata r.2 (r.2 + 1) = [] then return .inr (-1)
              else if sl s1.rawdata r.2 (r.2 + 1) = cs ">" then return .inr (r.2 + 1) else return .inl r.2
          else if c = cs ">" then return .inr (k + 1) else return .inl k : M U (Int ⊕ Int)) s1
          fun r s' => s' = s1 ∧ match r with
            | .inl k => j < k ∧ k ≤ s1.rawdata.length
            | .inr k => k = -1 ∨ (j ≤ k ∧ k ≤ s1.rawdata.length) := by
        intro k h1 h2 c
        rw [post_ite]
        split
        · posts []
          split
          · exact ⟨by trivial, .inl (by trivial)⟩
          · refine (hS.scan (k + 1) d s1 (by omega)).mono fun r s2 h => ?_
            obtain ⟨rfl, h⟩ := h
            split
            · exact ⟨by trivial, .inl (by omega)⟩
            · split
              · exact ⟨by trivial, .inl (by trivial)⟩
              · rename_i h3 h4
                have := lt_of_char (by omega) h4
                split
                · exact ⟨by trivial, .inr (by omega)⟩
                · exact ⟨by trivial, by omega⟩
        · exact last k h1 h2 c
      have value : ∀ (k : Int), j < k ∨ k = -1 → Post (do
          if sl s1.rawdata k (k + 1) = [] then return .inr (-1)
          else if sl s1.rawdata k (k + 1) = cs "'" ∨ sl s1.rawdata k (k + 1) = cs "\"" then
            match rmatch declstringRx s1.rawdata k with
            | none => return .inr (-1)
            | some m =>
              if sl s1.rawdata m.stop (m.stop + 1) = [] then return .inr (-1)
              else if sl s1.rawdata m.stop (m.stop + 1) = cs "#" then
                if slFrom s1.rawdata m.stop = cs "#" then return .inr (-1)
                else
                  let r ← S.scanName (m.stop + 1) d
                  if r.2 < 0 then return .inr r.2
                  else if sl s1.rawdata r.2 (r.2 + 1) = [] then return .inr (-1)
                  else if sl s1.rawdata r.2 (r.2 + 1) = cs ">" then return .inr (r.2 + 1) else return .inl r.2
              else if sl s1.rawdata m.stop (m.stop + 1) = cs ">" then return .inr (m.stop + 1) else return .inl m.stop
          else if sl s1.rawdata k (k + 1) = cs "#" then
            if slFrom s1.rawdata k = cs "#" then return .inr (-1)
            else
              let r ← S.scanName (k + 1) d
              if r.2 < 0 then return .inr r.2
              else if sl s1.rawdata r.2 (r.2 + 1) = [] then return .inr (-1)
              else if sl s1.rawdata r.2 (r.2 + 1) = cs ">" then return .inr (r.2 + 1) else return .inl r.2
          else if sl s1.rawdata k (k + 1) = cs ">" then return .inr (k + 1) else return .inl k : M U (Int ⊕ Int)) s1
          fun r s' => s' = s1 ∧ match r with
            | .inl k => j < k ∧ k ≤ s1.rawdata.length
            | .inr k => k = -1 ∨ (j ≤ k ∧ k ≤ s1.rawdata.length) := by
        intro k h1
        rw [post_ite]
        split
        · exact ⟨by trivial, .inl (by trivial)⟩
        · rename_i hc
          have hk0 : 0 ≤ k := by
            rcases h1 with h | h
            · omega
            · refine absurd ?_ hc
              rw [h]; unfold sl
              exact List.drop_eq_nil_of_le (by rw [List.length_take]; unfold clamp; simp)
          have hk := lt_of_char hk0 hc
          rw [post_ite]
          split
          · cases h : rmatch declstringRx s1.rawdata k with
            | none => exact ⟨by trivial, .inl (by trivial)⟩
            | some m =>
              have hm := string_post hk0 h
              dsimp only
              rw [post_ite]
              split
              · exact ⟨by trivial, .inl (by trivial)⟩
              · rename_i hc2
                exact hash m.stop (by omega) (lt_of_char (by omega) hc2) _
          · exact hash k (by omega) hk _
      unfold attlistPass
      rw [post_bind]
      refine (hS.scan j d s1 hj).mono fun r s2 h => ?_
      obtain ⟨rfl, h⟩ := h
      by_cases hr2 : r.2 < 0
      · rw [if_pos hr2]; exact ⟨by trivial, ok _ h⟩
      · rw [if_neg hr2]
        dsimp only
        by_cases h4 : sl s2.rawdata r.2 (r.2 + 1) = []
        · rw [if_pos h4]; exact ⟨by trivial, .inl (by trivial)⟩
        · rw [if_neg h4]
          have h5 := lt_of_char (by omega) h4
          by_cases h7 : sl s2.rawdata r.2 (r.2 + 1) = cs "("
          · rw [if_pos h7]
            by_cases h8 : (slFrom s2.rawdata r.2).contains 41 = true
            · rw [if_pos h8]
              by_cases h9 : slFrom s2.rawdata (skipSlice s2.rawdata (s2.rawdata.length + 1) (find s2.rawdata [41] r.2 + 1)) = []
              · rw [if_pos h9]; exact ⟨by trivial, .inl (by trivial)⟩
              · rw [if_neg h9]
                refine value _ (.inl ?_)
                have hb := find_bounds (t := s2.rawdata) (p := [41]) (i := r.2) (by omega)
                have hin : find s2.rawdata [41] r.2 ≠ -1 := find_mem (by omega) h8
                simp only [List.length_cons, List.length_nil] at hb
                have := skipSlice_post s2.rawdata (s2.rawdata.length + 1) (find s2.rawdata [41] r.2 + 1) (by omega) (by omega)
                omega
            · rw [if_neg h8]; exact ⟨by trivial, .inl (by trivial)⟩
          · rw [if_neg h7, post_bind]
            refine (hS.scan r.2 d s2 (by omega)).mono fun r2 s3 h6 => ?_
            obtain ⟨rfl, h6⟩ := h6
            exact value r2.2 (by omega)

/-! ### The subset and the whole declaration -/

theorem subset_post {S : Meths U} (hS : Plain S) (hn : S.doctypeNotation = fun i d s => doctypeNotationB S (enough s) i d s)
    (he : S.doctypeEntity = fun i d s => doctypeEntityB S (enough s) i d s) (ha : S.doctypeAttlist = fun i d s => doctypeAttlistB S (enough s) i d s)
    (hl : S.doctypeElement = doctypeElementB S) (i d : Int) (s : PS U) (h0 : 0 ≤ i) (hi : i ≤ s.rawdata.length) :
    Post (doctypeSubsetB S (enough s) i d) s fun k s' => s' = s ∧ (k = -1 ∨ (i ≤ k ∧ k ≤ s.rawdata.length)) := by
  unfold doctypeSubsetB
  rw [post_bind, post_get]
  refine (loop_post s (i - 1) (fun j hj => ?_) _ _ h0 (by omega) hi (by unfold enough; omega)).mono fun k s' h => ⟨h.1, by have := h.2; omega⟩
  have fail : ∀ (p : Int) (m : String), Post (do let _ ← S.updatepos d p; assertErr m : M U (Int ⊕ Int)) s fun r s' => s' = s ∧ match r with
      | .inl k => j < k ∧ k ≤ s.rawdata.length
      | .inr k => k = -1 ∨ (j ≤ k ∧ k ≤ s.rawdata.length) := fun p m => by rw [post_bind]; exact upd_fail hS d p m s _
  unfold subsetPass
  dsimp only
  by_cases hjn : j < s.rawdata.length
  case neg => rw [if_neg hjn]; exact ⟨by trivial, .inl (by trivial)⟩
  rw [if_pos hjn]
  cases hc : at? s.rawdata j with
  | none => dsimp only; rw [post_raise]; simp
  | some c =>
    dsimp only
    have after : ∀ (j' k : Int) (s1 : PS U), j ≤ j' → EndOf s j' k s1 → Post (if k < 0 then return .inr k else return .inl k : M U (Int ⊕ Int)) s1 fun r s' => s' = s ∧ match r with
        | .inl k => j < k ∧ k ≤ s.rawdata.length
        | .inr k => k = -1 ∨ (j ≤ k ∧ k ≤ s.rawdata.length) := by
      intro j' k s1 hj' h
      obtain ⟨rfl, h⟩ := h
      rw [post_ite]
      split
      · exact ⟨by trivial, by omega⟩
      · exact ⟨by trivial, by omega⟩
    by_cases h1 : c = 60
    · rw [if_pos h1]
      by_cases a1 : sl s.rawdata j (j + 2) = cs "<"
      · rw [if_pos a1]; exact ⟨by trivial, .inl (by trivial)⟩
      rw [if_neg a1]
      by_cases a2 : sl s.rawdata j (j + 2) ≠ cs "<!"
      · rw [if_pos a2]; exact fail _ _
      rw [if_neg a2]
      by_cases a3 : j + 2 = s.rawdata.length
      · rw [if_pos a3]; exact ⟨by trivial, .inl (by trivial)⟩
      rw [if_neg a3]
      by_cases a4 : j + 4 > s.rawdata.length
      · rw [if_pos a4]; exact ⟨by trivial, .inl (by trivial)⟩
      rw [if_neg a4]
      by_cases a5 : sl s.rawdata j (j + 4) = cs "<!--"
      · rw [if_pos a5, post_bind]; exact (hS.comment j s hj).mono fun k s1 h => after j k s1 (Int.le_refl _) h
      rw [if_neg a5, post_bind]
      refine (hS.scan (j + 2) d s (by omega)).mono fun r s1 h => ?_
      obtain ⟨rfl, h⟩ := h
      by_cases a6 : r.2 = -1
      · rw [if_pos a6]; exact ⟨by trivial, .inl (by trivial)⟩
      rw [if_neg a6]
      by_cases b1 : r.1 = some (cs "attlist")
      · rw [if_pos b1, post_bind, ha]; exact (attlist_post hS r.2 d s1 (by omega)).mono fun k s2 h => after r.2 k s2 (by omega) h
      rw [if_neg b1]
      by_cases b2 : r.1 = some (cs "element")
      · rw [if_pos b2, post_bind, hl]; exact (element_post hS r.2 d s1 (by omega)).mono fun k s2 h => after r.2 k s2 (by omega) h
      rw [if_neg b2]
      by_cases b3 : r.1 = some (cs "entity")
      · rw [if_pos b3, post_bind, he]; exact (entity_post hS r.2 d s1 (by omega)).mono fun k s2 h => after r.2 k s2 (by omega) h
      rw [if_neg b3]
      by_cases b4 : r.1 = some (cs "notation")
      · rw [if_pos b4, post_bind, hn]; exact (notation_post hS r.2 d s1 (by omega)).mono fun k s2 h => after r.2 k s2 (by omega) h
      rw [if_neg b4]
      exact fail _ _
    rw [if_neg h1]
    by_cases h2 : c = 37
    · rw [if_pos h2]
      by_cases a1 : j + 1 = s.rawdata.length
      · rw [if_pos a1]; exact ⟨by trivial, .inl (by trivial)⟩
      rw [if_neg a1, post_bind]
      refine (hS.scan (j + 1) d s (by omega)).mono fun r s1 h => ?_
      obtain ⟨rfl, h⟩ := h
      by_cases a2 : r.2 < 0
      · rw [if_pos a2]; exact ⟨by trivial, .inl (by show r.2 = -1; omega)⟩
      rw [if_neg a2]
      cases hx : at? s1.rawdata r.2 with
      | none => dsimp only; rw [post_raise]; simp
      | some x =>
        have : r.2 < s1.rawdata.length := by
          unfold at? at hx; rw [if_neg a2] at hx
          have := (List.getElem?_eq_some_iff.1 hx).1
          omega
        dsimp only
        rw [post_ite]
        split
        · exact ⟨by trivial, by omega⟩
        · exact ⟨by trivial, by omega⟩
    rw [if_neg h2]
    by_cases h3 : c = 93
    · rw [if_pos h3]
      have hw := skipWs_post s.rawdata (2 * s.rawdata.length + 1) (j + 1)
      rw [post_ite]
      split
      · rw [post_ite]
        split
        · exact ⟨by trivial, .inr (by omega)⟩
        · exact fail _ _
      · exact ⟨by trivial, .inl (by trivial)⟩
    rw [if_neg h3]
    by_cases h4 : isWs c = true
    · rw [if_pos h4]; exact ⟨by trivial, by omega⟩
    · rw [if_neg h4]; exact fail _ _

/-- The methods of `HTMLParser` and of a plain subclass of `ParserBase` are such scanners. -/
theorem plain_html (H : Handlers U) : Plain (mid2 H) where
  upd := rfl
  scan := fun i d s h0 => scan_post rfl i d s h0
  comment := fun i s h0 => by
    show Post (parseCommentH (leaf H) i false) s _
    unfold parseCommentH EndOf
    posts []
    split
    · trivial
    · rename_i hs
      have hs : startsAt s.rawdata (cs "<!--") i = true := by simpa using hs
      have hi : i < s.rawdata.length := by
        rcases (by omega : i < (s.rawdata.length : Int) ∨ (s.rawdata.length : Int) ≤ i) with h | h
        · exact h
        · unfold startsAt slFrom at hs
          rw [clamp_of h0, List.drop_eq_nil_of_le (by omega)] at hs
          cases hs
      cases h1 : rmatch commentabruptcloseRx s.rawdata (i + 4) with
      | some m =>
        have hb := rmatch_bounds h1
        have hl : commentabruptcloseRx.least = 1 := rfl
        simp only [Option.orElse]
        posts []
        exact ⟨by trivial, .inr (by omega)⟩
      | none => cases h2 : rsearch commentcloseRx' s.rawdata (i + 4) with
        | some m =>
          have hb := rsearch_bounds h2
          have hl : commentcloseRx'.least = 3 := rfl
          simp only [Option.orElse]
          posts []
          exact ⟨by trivial, .inr (by omega)⟩
        | none => simp only [Option.orElse]; exact ⟨by trivial, .inl (by trivial)⟩

/-- `self` of a plain subclass of `ParserBase` without its `_parse_doctype_subset`. -/
def baseS (H : Handlers U) : Meths U :=
  let S := { mid H with parseComment := parseCommentB (leaf H) }
  { S with
    parseMarkedSection := fun i => parseMarkedSectionB S i true
    doctypeElement := doctypeElementB S
    doctypeAttlist := fun i d => fueled fun n => doctypeAttlistB S n i d
    doctypeNotation := fun i d => fueled fun n => doctypeNotationB S n i d
    doctypeEntity := fun i d => fueled fun n => doctypeEntityB S n i d }

theorem plain_base (H : Handlers U) : Plain (baseS H) where
  upd := rfl
  scan := fun i d s h0 => scan_post rfl i d s h0
  comment := fun i s h0 => by
    show Post (parseCommentB (leaf H) i false) s _
    unfold parseCommentB EndOf
    posts []
    split
    · trivial
    · rename_i hs
      have hi : i < s.rawdata.length := lt_of_sl h0 (by simpa using hs) (by decide)
      cases h2 : rsearch commentcloseRx s.rawdata (i + 4) with
      | some m =>
        have hb := rsearch_bounds h2
        have hl : commentcloseRx.least = 3 := rfl
        posts []
        exact ⟨by trivial, .inr (by omega)⟩
      | none => exact ⟨by trivial, .inl (by trivial)⟩
end

end PyLean.TextLibs.Hp
