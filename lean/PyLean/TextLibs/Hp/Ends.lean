import PyLean.TextLibs.Hp.RxLaw
import PyLean.TextLibs.Hp.ParserOnly
import PyLean.TextLibs.HtmlProps

/-!
Every loop of the two modules ends, whatever text the parser has and whatever its handlers do: they can raise, change every attribute of the parser
and call back into it. In the model: `modelFuel`, the mark of a loop that ran out of passes, is no outcome, if it is none of the handlers.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

/-! ### Outcomes -/

section
variable {U α β : Type}

/-- Not a loop that ran out of passes; and `Q` of the value and the state, if there is a value. -/
def Post (m : M U α) (s : PS U) (Q : α → PS U → Prop) : Prop := match m s with
  | (.ok a, s') => Q a s'
  | (.error e, _) => e ≠ .modelFuel

theorem post_bind (m : M U α) (f : α → M U β) (s : PS U) (Q : β → PS U → Prop) : Post (m >>= f) s Q ↔ Post m s fun a s => Post (f a) s Q := by
  unfold Post; rw [bind_run]; rcases m s with ⟨e | a, s1⟩ <;> rfl
theorem post_pure (a : α) (s : PS U) (Q : α → PS U → Prop) : Post (pure a : M U α) s Q ↔ Q a s := Iff.rfl
theorem post_get (f : PS U → α) (s : PS U) (Q : α → PS U → Prop) : Post (get f) s Q ↔ Q (f s) s := Iff.rfl
theorem post_put (f : PS U → PS U) (s : PS U) (Q : Unit → PS U → Prop) : Post (put f) s Q ↔ Q () (f s) := Iff.rfl
theorem post_raise (e : PyExc) (s : PS U) (Q : α → PS U → Prop) : Post (raise e : M U α) s Q ↔ e ≠ .modelFuel := Iff.rfl
theorem post_assert (m : String) (s : PS U) (Q : α → PS U → Prop) : Post (assertErr m : M U α) s Q ↔ True := by
  simp [assertErr, post_raise]
theorem post_ite (c : Prop) [Decidable c] (a b : M U α) (s : PS U) (Q : α → PS U → Prop) :
    Post (if c then a else b) s Q ↔ if c then Post a s Q else Post b s Q := by split <;> rfl
theorem post_lift (r : Py α) (s : PS U) (Q : α → PS U → Prop) : Post (liftP r) s Q ↔ match r with
    | .ok a => Q a s
    | .error e => e ≠ .modelFuel := by cases r <;> rfl
theorem Post.mono {m : M U α} {s : PS U} {Q Q' : α → PS U → Prop} (h : Post m s Q) (hq : ∀ a s, Q a s → Q' a s) : Post m s Q' := by
  unfold Post at *; split at h <;> simp_all

theorem post_while {pass : β → M U (β ⊕ α)} {Q : α → PS U → Prop} (I : β → PS U → Prop) (size : β → Nat)
    (h : ∀ b s, I b s → Post (pass b) s fun r s' => match r with | .inl b' => I b' s' ∧ size b' < size b | .inr a => Q a s') :
    ∀ (n : Nat) (b : β) (s : PS U), I b s → size b < n → Post (whileX pass n b) s Q
  | 0, _, _, _, hn => by omega
  | n + 1, b, s, hi, hn => by
    rw [whileX, post_bind]
    refine (h b s hi).mono fun r s' hr => ?_
    cases r with
    | inl b' => exact post_while I size h n b' s' hr.1 (by have := hr.2; omega)
    | inr a => exact hr
end

macro "posts" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [post_bind, post_ite, post_pure, post_get, post_put, post_assert, post_raise, ne_eq, reduceCtorEq, not_false_eq_true, $l,*])

/-! ### How much a pattern reads -/

/-- The least number of characters that a pattern reads. -/
def Rx.least : Rx → Nat
  | .set _ => 1
  | .seq a b => a.least + b.least
  | .alt a b => min a.least b.least
  | .grp _ a => a.least
  | _ => 0

theorem reads_least {r : Rx} {s s' : At} (h : Reads r s s') : s.pos + r.least ≤ s'.pos := by
  induction h with
  | seq _ _ h1 h2 => simp only [Rx.least]; omega
  | left _ h | right _ h => simp only [Rx.least]; omega
  | round _ _ _ _ h2 => simp only [Rx.least] at *; omega
  | grp _ h => exact h
  | _ => simp [Rx.least]

theorem rmatch_bounds {r : Rx} {t : T} {i : Int} {m : Mt} (h : rmatch r t i = some m) :
    m.start = min i.toNat t.length ∧ m.start + r.least ≤ m.stop ∧ m.stop ≤ t.length := by
  obtain ⟨s', h1, h2⟩ := (rmatch_law r t i).2 m h
  subst h2
  obtain ⟨j, h3, h4, _⟩ := reads_fwd h1
  have := reads_least h1
  have e := atPos_fwd t i
  rw [e.1, List.length_drop] at h3
  exact ⟨rfl, this, by show s'.pos ≤ _; omega⟩

theorem rsearch_bounds {r : Rx} {t : T} {i : Int} {m : Mt} (h : rsearch r t i = some m) :
    min i.toNat t.length ≤ m.start ∧ m.start + r.least ≤ m.stop ∧ m.stop ≤ t.length := by
  have h1 := rsearch_law r t i
  rw [h] at h1
  obtain ⟨j, h3, h4, ⟨s', h5, h6, _⟩, _⟩ := h1
  obtain ⟨k, h7, h8, _⟩ := reads_fwd h5
  have := reads_least h5
  have e := atPos_fwd t i
  have hp : (atPos t i).pos = min i.toNat t.length := rfl
  have hs : ((atPos t i).skip j).pos = (atPos t i).pos + j := rfl
  have hr : ((atPos t i).skip j).rest.length = (atPos t i).rest.length - j := by simp [At.skip]
  rw [e.1, List.length_drop] at h3 hr
  omega

theorem clamp_of {n : Nat} {i : Int} (h0 : 0 ≤ i) : clamp n i = min i.toNat n := by unfold clamp; rw [if_neg (by omega)]

theorem findGo_bounds (p : T) : ∀ (t : T) (k j : Nat), findGo p k t = some j → k ≤ j ∧ j + p.length ≤ k + t.length ∧ p.isPrefixOf (t.drop (j - k)) = true
  | [], k, j, h => by
    rw [findGo] at h; split at h
    · rename_i hp; cases h
      have := (List.isPrefixOf_iff_prefix.1 hp).length_le
      exact ⟨Nat.le_refl _, by omega, by simpa using hp⟩
    · cases h
  | c :: t, k, j, h => by
    rw [findGo] at h; split at h
    · rename_i hp; cases h
      have := (List.isPrefixOf_iff_prefix.1 hp).length_le
      exact ⟨Nat.le_refl _, by omega, by simpa using hp⟩
    · obtain ⟨h1, h2, h3⟩ := findGo_bounds p t (k + 1) j h
      refine ⟨by omega, by simp only [List.length_cons]; omega, ?_⟩
      have : j - k = (j - (k + 1)) + 1 := by omega
      rw [this, List.drop_succ_cons]; exact h3

theorem find_bounds {t p : T} {i : Int} (h0 : 0 ≤ i) : find t p i = -1 ∨ (min i t.length ≤ find t p i ∧ find t p i + p.length ≤ t.length) := by
  unfold find
  cases h : findGo p (clamp t.length i) (slFrom t i) with
  | none => exact .inl rfl
  | some k =>
    have := findGo_bounds p _ _ _ h
    have hc := clamp_of (n := t.length) h0
    have hl : (slFrom t i).length = t.length - clamp t.length i := by simp [slFrom]
    refine .inr ⟨?_, ?_⟩ <;> simp only [] <;> omega

/-! ### `html.unescape` and the attributes -/

theorem takeSpan_length (p : Nat → Bool) : ∀ (m : Nat) (s : List Nat), (Html.takeSpan p m s).2.length ≤ s.length
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | m + 1, c :: s => by
    rw [Html.takeSpan]
    split
    · have := takeSpan_length p m s
      simp only [List.length_cons]; omega
    · exact Nat.le_refl _

theorem matchRef_length (r g rest : List Nat) (h : Html.matchRef r = some (g, rest)) : rest.length ≤ r.length := by
  have key : ∀ (p : Nat → Bool) (m : Nat) (s g r : List Nat), Html.runSemi p m s = some (g, r) → r.length ≤ s.length := by
    intro p m s g r h
    unfold Html.runSemi at h
    simp only [] at h
    split at h
    · cases h
    · cases h
      have h1 := takeSpan_length p m s
      have h2 : ∀ x : List Nat, (Html.optSemi x).2.length ≤ x.length := by
        intro x; unfold Html.optSemi; split <;> simp
      exact Nat.le_trans (h2 _) h1
  unfold Html.matchRef at h
  split at h
  · rename_i t
    split at h
    · rename_i g' r' h'; cases h; have := key _ _ _ _ _ h'; simp only [List.length_cons]; omega
    · split at h
      · rename_i x u _
        split at h
        · split at h
          · rename_i g' r' h'; cases h; have := key _ _ _ _ _ h'; simp only [List.length_cons]; omega
          · cases h
        · cases h
      · cases h
  · exact key _ _ _ _ _ h

theorem replaceCharref_fair (g : List Nat) : Html.replaceCharref g ≠ .error .modelFuel := by
  unfold Html.replaceCharref Html.intDec
  split
  · split
    · simp
    · split <;> rename_i h
      · simp
      · split at h
        · cases h; simp
        · cases h
  · simp

theorem subLoop_fair : ∀ (f : Nat) (s : List Nat), s.length < f → Html.subLoop f s ≠ .error .modelFuel
  | 0, _, h => by omega
  | f + 1, [], _ => by simp [Html.subLoop]
  | f + 1, c :: r, h => by
    simp only [List.length_cons] at h
    have h1 := subLoop_fair f r (by omega)
    rw [Html.subLoop]
    split
    · split
      · rename_i g rest hm
        have h2 := subLoop_fair f rest (by have := matchRef_length _ _ _ hm; omega)
        split
        · rename_i e he; intro h3; cases h3; exact replaceCharref_fair g he
        · split
          · rename_i e he; intro h3; cases h3; exact h2 he
          · simp
      · split
        · rename_i e he; intro h3; cases h3; exact h1 he
        · simp
    · split
      · rename_i e he; intro h3; cases h3; exact h1 he
      · simp

theorem unescape_fair (s : List Nat) : Html.unescape s ≠ .error .modelFuel := by
  unfold Html.unescape; split
  · simp
  · exact subLoop_fair _ _ (by omega)

theorem subRx_fair {p : Rx} {f : T → Py T} (hf : ∀ x, f x ≠ .error .modelFuel) : ∀ (n : Nat) (s : T), s.length < n → subRx p f n s ≠ .error .modelFuel
  | 0, _, h => by omega
  | n + 1, [], _ => by simp [subRx]
  | n + 1, c :: r, h => by
    simp only [List.length_cons] at h
    rw [subRx]
    split
    · rename_i m _
      have h2 := subRx_fair (p := p) hf n ((c :: r).drop (max m.stop 1)) (by simp only [List.length_drop, List.length_cons]; omega)
      have h1 := hf ((c :: r).take m.stop)
      cases h3 : f ((c :: r).take m.stop) with
      | error e => intro h4; cases h4; exact h1 h3
      | ok a => cases h5 : subRx p f n ((c :: r).drop (max m.stop 1)) with
        | error e => intro h4; simp only [bind, Except.bind] at h4; cases h4; exact h2 h5
        | ok b => simp [bind, Except.bind, pure, Except.pure]
    · have h2 := subRx_fair (p := p) hf n r (by omega)
      cases h5 : subRx p f n r with
      | error e => intro h4; simp only [bind, Except.bind] at h4; cases h4; exact h2 h5
      | ok b => simp [bind, Except.bind, pure, Except.pure]

theorem attrVal_fair (m : Mt) : attrVal m ≠ .error .modelFuel := by
  have hf : ∀ x, replaceAttrCharref x ≠ .error .modelFuel := by
    intro x; unfold replaceAttrCharref; split
    · exact unescape_fair _
    · split
      · exact unescape_fair _
      · simp
  have hu := fun v : T => subRx_fair (p := attrCharrefRx) hf (v.length + 1) v (Nat.lt_succ_self _)
  unfold attrVal
  split
  · simp
  · simp
  · split
    · simp
    · split
      · rename_i e he; intro h; cases h; exact hu _ he
      · simp

theorem attrLoop_fair (raw : T) (endpos : Int) : ∀ (n : Nat) (k : Int) (a : Attrs), 0 ≤ k → k ≤ raw.length → raw.length - k < n →
    attrLoop raw endpos n k a ≠ .error .modelFuel
  | 0, _, _, _, _, h => by omega
  | n + 1, k, a, h0, h1, h => by
    rw [attrLoop]
    split
    · split
      · simp
      · rename_i m hm
        have hb := rmatch_bounds hm
        have hl : attrfindRx.least = 1 := rfl
        cases hv : attrVal m with
        | error e => intro h4; simp only [bind, Except.bind] at h4; cases h4; exact attrVal_fair m hv
        | ok v => simp only [bind, Except.bind]; exact attrLoop_fair raw endpos n _ _ (by omega) (by omega) (by omega)
    · simp

/-! ### The methods -/

section
variable {U : Type}

/-- No handler stands for a loop that ran out of passes. -/
structure Handlers.Fair (H : Handlers U) : Prop where
  starttag : ∀ t a s, Post (H.starttag t a) s fun _ _ => True
  endtag : ∀ t s, Post (H.endtag t) s fun _ _ => True
  startend : ∀ f, H.startend = some f → ∀ t a s, Post (f t a) s fun _ _ => True
  data : ∀ t s, Post (H.data t) s fun _ _ => True
  charref : ∀ t s, Post (H.charref t) s fun _ _ => True
  entityref : ∀ t s, Post (H.entityref t) s fun _ _ => True
  comment : ∀ t s, Post (H.comment t) s fun _ _ => True
  decl : ∀ t s, Post (H.decl t) s fun _ _ => True
  pi : ∀ t s, Post (H.pi t) s fun _ _ => True
  unknown : ∀ t s, Post (H.unknown t) s fun _ _ => True

/-- The end of a construct that begins at `i`: `-1`, or behind `i`. -/
def Behind (i : Int) (k : Int) : Prop := k = -1 ∨ i < k

theorem updatepos_post (i j : Int) (s : PS U) : Post (updateposB i j) s fun k s' => k = j ∧ s'.rawdata = s.rawdata := by
  unfold updateposB
  posts []
  split
  · simp
  · split
    · split
      · posts []
      · posts []; simp
    · simp

theorem post_true {α : Type} {m : M U α} {s : PS U} {Q : α → PS U → Prop} (h : Post m s fun _ _ => True) (hq : ∀ a s, Q a s) : Post m s Q := h.mono fun a s _ => hq a s

theorem whole_post (i : Int) (h0 : 0 ≤ i) (s : PS U) : Post (checkWholeB i) s fun k s' => Behind i k ∧ k ≤ s.rawdata.length ∧ s' = s := by
  unfold checkWholeB
  posts []
  cases h : rmatch locatetagendRx s.rawdata (i + 1) with
  | none => posts []
  | some m =>
    have hb := rmatch_bounds h
    have hl : locatetagendRx.least = 1 := rfl
    posts []
    unfold Behind
    split
    · exact ⟨.inl rfl, by omega, by simp⟩
    · exact ⟨.inr (by omega), by omega, by simp⟩

theorem starttag_post {H : Handlers U} (hf : H.Fair) (i : Int) (h0 : 0 ≤ i) (s : PS U) : Post ((mid H).parseStarttag i) s fun k _ => Behind i k := by
  show Post (parseStarttagB (leaf H) i) s _
  unfold parseStarttagB
  posts []
  refine (whole_post i h0 _).mono fun e s1 he => ?_
  split
  · exact he.1
  · cases h : rmatch tagfindRx s1.rawdata (i + 1) with
    | none => posts []
    | some m =>
      posts []
      have hb := rmatch_bounds h
      have ha := attrLoop_fair s1.rawdata e (s1.rawdata.length + 1) m.stop [] (by omega) (by omega) (by omega)
      rw [post_lift]
      cases h2 : attrLoop s1.rawdata e (s1.rawdata.length + 1) m.stop [] with
      | error x => rw [h2] at ha; exact fun h => ha (by rw [h])
      | ok r =>
        posts []
        split
        · exact post_true (hf.data _ _) fun _ _ => he.1
        · split
          · show Post (H.startend.getD _ _ _) _ _
            cases h3 : H.startend with
            | some f => exact post_true (hf.startend f h3 _ _ _) fun _ _ => he.1
            | none =>
              show Post (H.starttag _ _ >>= fun _ => H.endtag _) _ _
              rw [post_bind]
              exact post_true (hf.starttag _ _ _) fun _ _ => post_true (hf.endtag _ _) fun _ _ => he.1
          · refine post_true (hf.starttag _ _ _) fun _ s2 => ?_
            have hc : ∀ (t : T) (b : Bool) (s : PS U), Post ((leaf H).setCdataMode t b) s fun _ _ => Behind i e := by
              intro t b s
              show Post (setCdataModeB t b) s _
              unfold setCdataModeB; posts []; split
              · exact he.1
              · split <;> exact he.1
            split
            · exact hc _ _ _
            · split
              · exact hc _ _ _
              · split
                · exact hc _ _ _
                · split
                  · exact hc _ _ _
                  · exact he.1

theorem comment_post {H : Handlers U} (hf : H.Fair) (i : Int) (h0 : 0 ≤ i) (b : Bool) (s : PS U) : Post ((mid H).parseComment i b) s fun k _ => Behind i k := by
  show Post (parseCommentH (leaf H) i b) s _
  unfold parseCommentH
  posts []
  split
  · trivial
  · have fin : ∀ m : Mt, m.start + 1 ≤ m.stop → min (i + 4).toNat s.rawdata.length ≤ m.start → startsAt s.rawdata (cs "<!--") i = true →
        Post (do if b then (leaf H).handleComment (sl s.rawdata (i + 4) m.start)
                 return (m.stop : Int)) s fun k _ => Behind i k := by
      intro m h1 h2 h3
      have hi : i < s.rawdata.length := by
        rcases (by omega : i < (s.rawdata.length : Int) ∨ (s.rawdata.length : Int) ≤ i) with h | h
        · exact h
        · unfold startsAt slFrom at h3
          rw [clamp_of h0, List.drop_eq_nil_of_le (by omega)] at h3
          cases h3
      have hb : Behind i m.stop := .inr (by omega)
      posts []
      split
      · exact post_true (hf.comment _ _) fun _ _ => hb
      · exact hb
    rename_i hs
    have hs : startsAt s.rawdata (cs "<!--") i = true := by simpa using hs
    cases h1 : rmatch commentabruptcloseRx s.rawdata (i + 4) with
    | some m =>
      have hb := rmatch_bounds h1
      have hl : commentabruptcloseRx.least = 1 := rfl
      exact fin m (by omega) (by omega) hs
    | none => cases h2 : rsearch commentcloseRx' s.rawdata (i + 4) with
      | some m =>
        have hb := rsearch_bounds h2
        have hl : commentcloseRx'.least = 3 := rfl
        exact fin m (by omega) (by omega) hs
      | none => exact .inl rfl

theorem bogus_post {H : Handlers U} (hf : H.Fair) (i : Int) (h0 : 0 ≤ i) (s : PS U) (hi : i < s.rawdata.length) :
    Post ((mid H).parseBogusComment i) s fun k _ => Behind i k := by
  show Post (parseBogusCommentB (leaf H) i true) s _
  unfold parseBogusCommentB
  posts []
  split
  · trivial
  · have hb := find_bounds (t := s.rawdata) (p := [62]) (i := i + 2) (by omega)
    split
    · exact .inl rfl
    · exact post_true (hf.comment _ _) fun _ _ => .inr (by simp only [List.length_cons, List.length_nil] at hb; omega)

theorem lt_of_sl {t p : T} {i j : Int} (h0 : 0 ≤ i) (h : sl t i j = p) (hp : p ≠ []) : i < t.length := by
  rcases (by omega : i < (t.length : Int) ∨ (t.length : Int) ≤ i) with h1 | h1
  · exact h1
  · refine absurd ?_ hp
    rw [← h]; unfold sl; rw [clamp_of h0]
    exact List.drop_eq_nil_of_le (by rw [List.length_take]; omega)

theorem pi_post {H : Handlers U} (hf : H.Fair) (i : Int) (h0 : 0 ≤ i) (s : PS U) :
    Post ((mid H).parsePi i) s fun k _ => Behind i k := by
  show Post (parsePiB (leaf H) i) s _
  unfold parsePiB
  posts []
  split
  · trivial
  · rename_i hs
    have hi : i < s.rawdata.length := lt_of_sl h0 (by simpa using hs) (by decide)
    cases h : rsearch picloseRx s.rawdata (i + 2) with
    | none => exact .inl rfl
    | some m =>
      have hb := rsearch_bounds h
      have hl : picloseRx.least = 1 := rfl
      posts []
      exact post_true (hf.pi _ _) fun _ _ => .inr (by omega)

theorem endtag_post {H : Handlers U} (hf : H.Fair) (i : Int) (h0 : 0 ≤ i) (s : PS U) : Post ((mid2 H).parseEndtag i) s fun k _ => Behind i k := by
  show Post (parseEndtagB (mid H) i) s _
  unfold parseEndtagB
  posts []
  split
  · trivial
  · rename_i hs
    have hi : i < s.rawdata.length := lt_of_sl h0 (by simpa using hs) (by decide)
    split
    · exact .inl rfl
    · split
      · split
        · exact .inr (by omega)
        · exact bogus_post hf i h0 s hi
      · cases h : rmatch locatetagendRx s.rawdata (i + 2) with
        | none => posts []
        | some m =>
          have hb := rmatch_bounds h
          have hl : locatetagendRx.least = 1 := rfl
          posts []
          split
          · exact .inl rfl
          · cases h2 : rmatch tagfindRx s.rawdata (i + 2) with
            | none => posts []
            | some t =>
              posts []
              exact post_true (hf.endtag _ _) fun _ _ => .inr (by omega)

theorem htmlDecl_post {H : Handlers U} (hf : H.Fair) (i : Int) (h0 : 0 ≤ i) (s : PS U) : Post ((mid2 H).parseHtmlDeclaration i) s fun k _ => Behind i k := by
  show Post (parseHtmlDeclarationB (mid H) i) s _
  unfold parseHtmlDeclarationB
  posts []
  split
  · trivial
  · rename_i hs
    have hi : i < s.rawdata.length := lt_of_sl h0 (by simpa using hs) (by decide)
    have b1 := find_bounds (t := s.rawdata) (p := cs "]]>") (i := i + 9) (by omega)
    have b2 := find_bounds (t := s.rawdata) (p := [62]) (i := i + 9) (by omega)
    split
    · exact comment_post hf i h0 true s
    · split
      · split
        · exact .inl rfl
        · exact post_true (hf.unknown _ _) fun _ _ => .inr (by omega)
      · split
        · split
          · exact .inl rfl
          · exact post_true (hf.decl _ _) fun _ _ => .inr (by omega)
        · exact bogus_post hf i h0 s hi

theorem dataEnd_ge (raw : T) (s : PS U) (i : Int) (h0 : 0 ≤ i) (hi : i < raw.length) (j : Int) (h : dataEnd raw s i = some j) : i ≤ j := by
  unfold dataEnd at h
  have b := find_bounds (t := raw) (p := [60]) h0
  simp only [] at h
  split at h
  · split at h
    · split at h
      · cases h; omega
      · split at h
        · cases h; omega
        · cases h
    · cases h; omega
  · split at h
    · rename_i m hm; cases h; have := rsearch_bounds hm; omega
    · split at h
      · cases h
      · cases h; omega

theorem gaData_post {H : Handlers U} (hf : H.Fair) (t : T) (s : PS U) : Post (gaData (mid2 H) t) s fun _ _ => True := by
  unfold gaData
  posts []
  split
  · rw [post_lift]
    have := unescape_fair t
    cases h : Html.unescape t with
    | error e => rw [h] at this; exact fun h => this (by rw [h])
    | ok t => exact hf.data _ _
  · exact hf.data _ _

theorem unfinished_post {H : Handlers U} (hf : H.Fair) (raw : T) (i : Int) (s : PS U) : Post (gaUnfinished (mid2 H) raw i) s fun _ _ => True := by
  unfold gaUnfinished
  posts []
  repeat' split
  all_goals first | trivial | exact hf.data _ _ | exact hf.comment _ _ | exact hf.unknown _ _ | exact hf.decl _ _ | exact hf.pi _ _

/-- A pass goes on only further behind. -/
def Onward (raw : T) (i : Int) (r : Int ⊕ Int) : Prop := match r with
  | .inl k => i < k
  | .inr _ => True

theorem semiEnd_ge (raw : T) (k : Int) : k - 1 ≤ semiEnd raw k := by unfold semiEnd; split <;> omega

theorem gaPass_post {H : Handlers U} (hf : H.Fair) (raw : T) (e : Bool) (i : Int) (h0 : 0 ≤ i) (s : PS U) :
    Post (gaPass (mid2 H) raw e i) s fun r _ => Onward raw i r := by
  have mv : ∀ (i j : Int) (s : PS U) (Q : Int → PS U → Prop), (∀ s, Q j s) → Post ((mid2 H).updatepos i j) s Q := fun i j s Q hq =>
    (updatepos_post i j s).mono fun k s hk => by rw [hk.1]; exact hq s
  unfold gaPass
  posts []
  split
  case isFalse => trivial
  case isTrue hi =>
  unfold Post
  rw [gaText_run]
  show Post _ _ _
  cases hd : dataEnd raw s i with
  | none => trivial
  | some j =>
    have hj := dataEnd_ge raw s i h0 hi j hd
    have thing : ∀ s : PS U, Post (do
        let i ← (mid2 H).updatepos i j
        if i = raw.length then return .inr i
        else if startsAt raw (cs "<") i then gaMarkup (mid2 H) raw e i
        else if startsAt raw (cs "&#") i then gaCharref (mid2 H) raw e i
        else if startsAt raw (cs "&") i then gaEntityref (mid2 H) raw e i
        else assertErr "interesting.search() lied") s fun r _ => Onward raw i r := by
      intro s
      posts []
      refine mv _ _ _ _ fun s => ?_
      split
      · trivial
      · have lt : ∀ p : T, p ≠ [] → startsAt raw p j = true → j < raw.length := by
          intro p hp h
          rcases (by omega : j < (raw.length : Int) ∨ (raw.length : Int) ≤ j) with h1 | h1
          · exact h1
          · unfold startsAt slFrom at h
            rw [clamp_of (by omega), List.drop_eq_nil_of_le (by omega)] at h
            cases p with
            | nil => exact absurd rfl hp
            | cons => cases h
        split
        · rename_i hs
          have hlt := lt _ (by decide) hs
          have done : ∀ (k : Int) (s : PS U), Behind j k → Post (do
              if k < 0 then
                if !e then return .inr j
                else
                  gaUnfinished (mid2 H) raw j
                  let i ← (mid2 H).updatepos j raw.length
                  return .inl i
              else
                let i ← (mid2 H).updatepos j k
                return .inl i : M U (Int ⊕ Int)) s fun r _ => Onward raw i r := by
            intro k s hk
            posts []
            split
            · split
              · trivial
              · exact post_true (unfinished_post hf _ _ _) fun _ _ => mv _ _ _ _ fun s => by simp only [Onward]; omega
            · refine mv _ _ _ _ fun s => ?_
              have : j < k := by unfold Behind at hk; omega
              simp only [Onward]; omega
          unfold gaMarkup
          posts []
          have hj0 : 0 ≤ j := by omega
          split
          · exact (starttag_post hf j hj0 s).mono fun k s hk => by have h := done k s hk; simp only [post_bind, post_ite, post_pure] at h; exact h
          · split
            · exact (endtag_post hf j hj0 s).mono fun k s hk => by have h := done k s hk; simp only [post_bind, post_ite, post_pure] at h; exact h
            · split
              · exact (comment_post hf j hj0 true s).mono fun k s hk => by have h := done k s hk; simp only [post_bind, post_ite, post_pure] at h; exact h
              · split
                · exact (pi_post hf j hj0 s).mono fun k s hk => by have h := done k s hk; simp only [post_bind, post_ite, post_pure] at h; exact h
                · split
                  · exact (htmlDecl_post hf j hj0 s).mono fun k s hk => by have h := done k s hk; simp only [post_bind, post_ite, post_pure] at h; exact h
                  · split
                    · exact post_true (hf.data _ _) fun _ s => by have h := done (j + 1) s (.inr (by omega)); simp only [post_bind, post_ite, post_pure] at h; exact h
                    · trivial
        · split
          · unfold gaCharref
            cases h : rmatch charrefRx raw j with
            | some m =>
              have hb := rmatch_bounds h
              have hl : charrefRx.least = 4 := rfl
              have hse := semiEnd_ge raw m.stop
              posts []
              exact post_true (hf.charref _ _) fun _ _ => mv _ _ _ _ fun s => by simp only [Onward]; omega
            | none =>
              posts []
              split
              · split
                · exact post_true (hf.charref _ _) fun _ _ => mv _ _ _ _ fun s => trivial
                · trivial
              · split
                · exact post_true (hf.data _ _) fun _ _ => mv _ _ _ _ fun s => by simp only [Onward]; omega
                · trivial
          · split
            · unfold gaEntityref
              cases h : rmatch entityrefRx raw j with
              | some m =>
                have hb := rmatch_bounds h
                have hl : entityrefRx.least = 3 := rfl
                have hse := semiEnd_ge raw m.stop
                posts []
                exact post_true (hf.entityref _ _) fun _ _ => mv _ _ _ _ fun s => by simp only [Onward]; omega
              | none =>
                posts []
                split
                · split
                  · exact post_true (hf.entityref _ _) fun _ _ => mv _ _ _ _ fun s => trivial
                  · trivial
                · split
                  · exact post_true (hf.data _ _) fun _ _ => mv _ _ _ _ fun s => by simp only [Onward]; omega
                  · trivial
            · trivial
    show Post (if i < j then _ else _) _ _
    by_cases hij : i < j
    · rw [if_pos hij, post_bind]
      exact post_true (gaData_post hf _ _) fun _ s => thing s
    · rw [if_neg hij]
      exact thing s

/-- `goahead` ends. -/
theorem goahead_post {H : Handlers U} (hf : H.Fair) (e : Bool) (s : PS U) : Post ((html H).goahead e) s fun _ _ => True := by
  show Post (fueled fun n => goaheadB (mid2 H) n e) s _
  show Post (goaheadB (mid2 H) (enough s) e) s _
  unfold goaheadB
  posts []
  refine Post.mono (post_while (Q := fun _ _ => True) (fun i _ => 0 ≤ i) (fun i => ((s.rawdata.length : Int) - i).toNat) (fun i s1 h0 => ?_) _ _ _ (Int.le_refl 0) (by unfold enough; omega)) fun i s1 _ => ?_
  · by_cases hi : i < s.rawdata.length
    · refine (gaPass_post hf s.rawdata e i h0 s1).mono fun r _ hr => ?_
      cases r with
      | inl k => simp only [Onward] at hr; exact ⟨by omega, by omega⟩
      | inr k => trivial
    · unfold gaPass; posts []; rw [if_neg hi]; trivial
  · split
    · exact post_true (gaData_post hf _ _) fun _ s => (updatepos_post _ _ _).mono fun _ _ _ => trivial
    · trivial

/-- `feed` and `close` end. -/
theorem feed_post {H : Handlers U} (hf : H.Fair) (t : T) (s : PS U) : Post (feedB (html H) t) s fun _ _ => True := by
  unfold feedB
  posts []
  split
  · trivial
  · split
    · exact post_true (goahead_post hf _ _) fun _ _ => by split <;> trivial
    · exact post_true (goahead_post hf _ _) fun _ _ => by split <;> trivial
theorem close_post {H : Handlers U} (hf : H.Fair) (s : PS U) : Post (closeB (html H)) s fun _ _ => True := by
  unfold closeB
  posts []
  split <;> exact goahead_post hf _ _
end

end PyLean.TextLibs.Hp
