import PyLean.TextLibs.Hp.Base

/-!
What a pattern matches, without a scanner: `Reads r s s'` says that `r` can read the text from `s` to `s'`. `Rx.m` finds a way whenever there is one
(`m_complete`), finds only such ways (`m_sound`), and what it finds does not depend on what stands behind the last character it looked at
(`m_more`).
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

inductive Reads : Rx → At → At → Prop
  | eps {s} : Reads .eps s s
  | set {p s c r} : s.rest = c :: r → p c = true → Reads (.set p) s { s with prev := some c, pos := s.pos + 1, rest := r }
  | seq {a b s s1 s2} : Reads a s s1 → Reads b s1 s2 → Reads (.seq a b) s s2
  | left {a b s s1} : Reads a s s1 → Reads (.alt a b) s s1
  | right {a b s s1} : Reads b s s1 → Reads (.alt a b) s s1
  | done {a s} : Reads (.star a) s s
  /-- One more round, which moves on. -/
  | round {a s s1 s2} : Reads a s s1 → s.pos < s1.pos → Reads (.star a) s1 s2 → Reads (.star a) s s2
  | ahead {p s c r} : s.rest = c :: r → p c = true → Reads (.ahead p) s s
  | notAhead {p s} : (∀ c r, s.rest = c :: r → p c = false) → Reads (.notAhead p) s s
  | behind {p s c} : s.prev = some c → p c = true → Reads (.behind p) s s
  | eof {s} : s.rest = [] → Reads .eof s s
  | grp {n a s s1} : Reads a s s1 → Reads (.grp n a) s { s1 with caps := (n, s.rest.take (s1.pos - s.pos)) :: s1.caps }

/-- `s'` is `j` characters behind `s`. -/
def Fwd (s s' : At) (j : Nat) : Prop :=
  j ≤ s.rest.length ∧ s'.pos = s.pos + j ∧ s'.rest = s.rest.drop j ∧ s'.prev = if j = 0 then s.prev else s.rest[j - 1]?

theorem Fwd.refl (s : At) : Fwd s s 0 := ⟨Nat.zero_le _, rfl, rfl, by simp⟩
theorem Fwd.trans {s s1 s2 : At} {i j : Nat} (h : Fwd s s1 i) (h' : Fwd s1 s2 j) : Fwd s s2 (i + j) := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  rw [a3, List.length_drop] at b1
  refine ⟨by omega, by omega, by rw [b3, a3, List.drop_drop], ?_⟩
  rw [b4]
  by_cases hj : j = 0
  · subst hj; simp [a4]
  · have : i + j ≠ 0 := by omega
    simp only [hj, this, if_false, a3, List.getElem?_drop]
    congr 1; omega

theorem reads_fwd {r : Rx} {s s' : At} (h : Reads r s s') : ∃ j, Fwd s s' j := by
  induction h with
  | eps | done | ahead | notAhead | behind | eof => exact ⟨0, Fwd.refl _⟩
  | @set p s c r h _ => exact ⟨1, by rw [h]; simp, rfl, by simp [h], by simp [h]⟩
  | seq _ _ h1 h2 => obtain ⟨i, h1⟩ := h1; obtain ⟨j, h2⟩ := h2; exact ⟨_, h1.trans h2⟩
  | left _ h | right _ h => exact h
  | round _ _ _ h1 h2 => obtain ⟨i, h1⟩ := h1; obtain ⟨j, h2⟩ := h2; exact ⟨_, h1.trans h2⟩
  | grp _ h => obtain ⟨j, h1, h2, h3, h4⟩ := h; exact ⟨j, h1, h2, h3, h4⟩

theorem starM_sound {a : Rx} (ih : ∀ (s : At) (k : At → Option At) (e : At), a.m s k = some e → ∃ s', Reads a s s' ∧ k s' = some e) :
    ∀ (n : Nat) (s : At) (k : At → Option At) (e : At), starM a.m n s k = some e → ∃ s', Reads (.star a) s s' ∧ k s' = some e
  | 0, s, k, e, h => ⟨s, .done, h⟩
  | n + 1, s, k, e, h => by
    rw [starM] at h
    split at h
    · rename_i x hx
      cases h
      obtain ⟨s1, h1, h2⟩ := ih _ _ _ hx
      split at h2
      · rename_i hp
        obtain ⟨s2, h3, h4⟩ := starM_sound ih n s1 k _ h2
        exact ⟨s2, .round h1 hp h3, h4⟩
      · cases h2
    · exact ⟨s, .done, h⟩

/-- What is found is a way to read the text, and the rest succeeds after it. -/
theorem m_sound : ∀ (r : Rx) (s : At) (k : At → Option At) (e : At), r.m s k = some e → ∃ s', Reads r s s' ∧ k s' = some e
  | .eps, s, k, e, h => ⟨s, .eps, h⟩
  | .set p, s, k, e, h => by
    rw [Rx.m] at h
    split at h
    · cases h
    · rename_i c r hr
      split at h
      · rename_i hp; exact ⟨_, .set hr hp, h⟩
      · cases h
  | .seq a b, s, k, e, h => by
    obtain ⟨s1, h1, h2⟩ := m_sound a s _ e h
    obtain ⟨s2, h3, h4⟩ := m_sound b s1 k e h2
    exact ⟨s2, .seq h1 h3, h4⟩
  | .alt a b, s, k, e, h => by
    rw [Rx.m] at h
    split at h
    · rename_i x hx; cases h; obtain ⟨s1, h1, h2⟩ := m_sound a s k _ hx; exact ⟨s1, .left h1, h2⟩
    · obtain ⟨s1, h1, h2⟩ := m_sound b s k _ h; exact ⟨s1, .right h1, h2⟩
  | .star a, s, k, e, h => starM_sound (m_sound a) _ s k e h
  | .ahead p, s, k, e, h => by
    rw [Rx.m] at h
    split at h
    · cases h
    · rename_i hr; split at h
      · rename_i hp; exact ⟨s, .ahead hr hp, h⟩
      · cases h
  | .notAhead p, s, k, e, h => by
    rw [Rx.m] at h
    split at h
    · rename_i hr; exact ⟨s, .notAhead (by simp [hr]), h⟩
    · rename_i c r hr; split at h
      · cases h
      · rename_i hp; refine ⟨s, .notAhead fun c' r' h' => ?_, h⟩
        rw [hr] at h'; cases h'; simpa using hp
  | .behind p, s, k, e, h => by
    rw [Rx.m] at h
    split at h
    · cases h
    · rename_i hr; split at h
      · rename_i hp; exact ⟨s, .behind hr hp, h⟩
      · cases h
  | .eof, s, k, e, h => by
    rw [Rx.m] at h
    split at h
    · rename_i hr; exact ⟨s, .eof hr, h⟩
    · cases h
  | .grp n a, s, k, e, h => by
    obtain ⟨s1, h1, h2⟩ := m_sound a s _ e h
    exact ⟨_, .grp h1, h2⟩

theorem starM_complete {a : Rx} (ih : ∀ {s s' : At}, Reads a s s' → ∀ k : At → Option At, (k s').isSome → (a.m s k).isSome) {r : Rx} {s s' : At}
    (h : Reads r s s') (hr : r = .star a) : ∀ (n : Nat) (k : At → Option At), s.rest.length ≤ n → (k s').isSome → (starM a.m n s k).isSome := by
  induction h with
  | done =>
    intro n k _ hk
    cases n with
    | zero => exact hk
    | succ n => rw [starM]; split
                · rfl
                · exact hk
  | @round b s s1 s2 h1 hp h2 _ ih2 =>
    cases hr
    intro n k hn hk
    obtain ⟨j, hj⟩ := reads_fwd h1
    cases n with
    | zero => have := hj.1; have := hj.2.1; omega
    | succ n =>
      rw [starM]
      have := ih h1 (fun s' => if s.pos < s'.pos then starM a.m n s' k else none) (by
        simp only [hp, if_true]
        refine ih2 rfl n k ?_ hk
        rw [hj.2.2.1, List.length_drop]; have := hj.2.1; omega)
      split
      · rfl
      · rename_i hx; rw [hx] at this; cases this
  | _ => cases hr

/-- If the text can be read up to a place after which the rest succeeds, something is found. -/
theorem m_complete : ∀ (r : Rx) {s s' : At}, Reads r s s' → ∀ k : At → Option At, (k s').isSome → (r.m s k).isSome
  | .star a, s, s', h, k, hk => starM_complete (m_complete a) h rfl _ k (Nat.le_refl _) hk
  | .eps, _, _, .eps, k, hk => hk
  | .set p, _, _, .set hr hp, k, hk => by rw [Rx.m, hr]; simpa [hp] using hk
  | .seq a b, _, _, .seq h1 h2, k, hk => m_complete a h1 _ (m_complete b h2 k hk)
  | .alt a b, _, _, .left h, k, hk => by
    rw [Rx.m]; split
    · rfl
    · rename_i hx; have := m_complete a h k hk; rw [hx] at this; cases this
  | .alt a b, _, _, .right h, k, hk => by
    rw [Rx.m]; split
    · rfl
    · exact m_complete b h k hk
  | .ahead p, _, _, .ahead hr hp, k, hk => by rw [Rx.m, hr]; simpa [hp] using hk
  | .notAhead p, s, _, .notAhead h, k, hk => by
    rw [Rx.m]; split
    · exact hk
    · rename_i c r hr; simpa [h c r hr] using hk
  | .behind p, _, _, .behind hr hp, k, hk => by rw [Rx.m, hr]; simpa [hp] using hk
  | .eof, _, _, .eof hr, k, hk => by rw [Rx.m]; simpa [hr] using hk
  | .grp n a, _, _, .grp h, k, hk => m_complete a h _ hk

/-! ### `match` and `search` -/

theorem atPos_fwd (t : T) (i : Int) : (atPos t i).rest = t.drop (atPos t i).pos ∧ (atPos t i).pos ≤ t.length := by
  unfold atPos; exact ⟨rfl, Nat.min_le_right _ _⟩

/-- `p.match(t, i)` gives a match exactly when the pattern can read some of the text from `i` on; and what it gives is one way to read it. -/
theorem rmatch_law (r : Rx) (t : T) (i : Int) :
    ((rmatch r t i).isSome ↔ ∃ s', Reads r (atPos t i) s') ∧
    ∀ m, rmatch r t i = some m → ∃ s', Reads r (atPos t i) s' ∧ m = ⟨(atPos t i).pos, s'.pos, s'.caps⟩ := by
  unfold rmatch
  refine ⟨⟨fun h => ?_, fun ⟨s', h⟩ => ?_⟩, fun m h => ?_⟩
  · cases hm : r.m (atPos t i) some with
    | none => simp [hm] at h
    | some e => obtain ⟨s', h1, _⟩ := m_sound _ _ _ _ hm; exact ⟨s', h1⟩
  · have := m_complete r h some (by rfl)
    simpa using this
  · cases hm : r.m (atPos t i) some with
    | none => simp [hm] at h
    | some e =>
      obtain ⟨s', h1, h2⟩ := m_sound _ _ _ _ hm
      cases h2; simp only [hm, Option.map_some, Option.some.injEq] at h
      exact ⟨e, h1, h.symm⟩

/-- The state at `j` characters behind `s`. -/
def At.skip (s : At) (j : Nat) : At := { s with prev := if j = 0 then s.prev else s.rest[j - 1]?, pos := s.pos + j, rest := s.rest.drop j }

theorem skip_zero (s : At) : s.skip 0 = s := by unfold At.skip; simp
theorem skip_succ {s : At} {c : Nat} {r : T} (h : s.rest = c :: r) (j : Nat) :
    s.skip (j + 1) = ({ s with prev := some c, pos := s.pos + 1, rest := r } : At).skip j := by
  unfold At.skip
  simp only [h, List.drop_succ_cons, At.mk.injEq, and_true, true_and, Nat.add_sub_cancel, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false]
  refine ⟨?_, by omega⟩
  cases j with
  | zero => simp
  | succ j => simp

theorem searchGo_law (r : Rx) : ∀ (t : T) (prev : Option Nat) (p : Nat),
    match searchGo r prev p t with
    | none => ∀ j, j ≤ t.length → r.m (At.skip ⟨prev, p, t, []⟩ j) some = none
    | some m => ∃ j, j ≤ t.length ∧ m.start = p + j ∧ (∃ e, r.m (At.skip ⟨prev, p, t, []⟩ j) some = some e ∧ m.stop = e.pos ∧ m.caps = e.caps) ∧
        ∀ i, i < j → r.m (At.skip ⟨prev, p, t, []⟩ i) some = none
  | [], prev, p => by
    rw [searchGo]
    cases h : r.m ⟨prev, p, [], []⟩ some with
    | none =>
      intro j hj
      have : j = 0 := by simpa using hj
      subst this; rw [skip_zero]; exact h
    | some e => exact ⟨0, Nat.le_refl _, rfl, ⟨e, by rw [skip_zero]; exact h, rfl, rfl⟩, by omega⟩
  | c :: t, prev, p => by
    rw [searchGo]
    cases h : r.m ⟨prev, p, c :: t, []⟩ some with
    | some e => exact ⟨0, Nat.zero_le _, rfl, ⟨e, by rw [skip_zero]; exact h, rfl, rfl⟩, by omega⟩
    | none =>
      have ih := searchGo_law r t (some c) (p + 1)
      simp only []
      cases h2 : searchGo r (some c) (p + 1) t with
      | none =>
        rw [h2] at ih
        intro j hj
        cases j with
        | zero => rw [skip_zero]; exact h
        | succ j => rw [skip_succ rfl]; exact ih j (by simpa using hj)
      | some m =>
        rw [h2] at ih
        obtain ⟨j, h3, h4, h5, h6⟩ := ih
        refine ⟨j + 1, by simpa using h3, by omega, by rw [skip_succ rfl]; exact h5, fun i hi => ?_⟩
        cases i with
        | zero => rw [skip_zero]; exact h
        | succ i => rw [skip_succ rfl]; exact h6 i (by omega)

/-- `p.search(t, i)`: a match at the first place from `i` on where the pattern can read some of the text; none if there is no such place. -/
theorem rsearch_law (r : Rx) (t : T) (i : Int) : match rsearch r t i with
    | none => ∀ j, j ≤ (atPos t i).rest.length → ¬∃ s', Reads r ((atPos t i).skip j) s'
    | some m => ∃ j, j ≤ (atPos t i).rest.length ∧ m.start = (atPos t i).pos + j ∧ (∃ s', Reads r ((atPos t i).skip j) s' ∧ m.stop = s'.pos ∧ m.caps = s'.caps) ∧
        ∀ k, k < j → ¬∃ s', Reads r ((atPos t i).skip k) s' := by
  have no : ∀ s, r.m s some = none → ¬∃ s', Reads r s s' := fun s h ⟨s', h'⟩ => by
    have := m_complete r h' some (by rfl); rw [h] at this; cases this
  have h := searchGo_law r (atPos t i).rest (atPos t i).prev (atPos t i).pos
  unfold rsearch
  have e : (⟨(atPos t i).prev, (atPos t i).pos, (atPos t i).rest, []⟩ : At) = atPos t i := rfl
  rw [e] at h
  cases h2 : searchGo r (atPos t i).prev (atPos t i).pos (atPos t i).rest with
  | none => rw [h2] at h; exact fun j hj => no _ (h j hj)
  | some m =>
    rw [h2] at h
    obtain ⟨j, h3, h4, ⟨x, h5, h6, h7⟩, h8⟩ := h
    obtain ⟨s', h9, h10⟩ := m_sound _ _ _ _ h5
    cases h10
    exact ⟨j, h3, h4, ⟨x, h9, h6, h7⟩, fun k hk => no _ (h8 k hk)⟩

/-! ### More text -/

/-- The same place in a longer text. -/
def At.more (s : At) (b : T) : At := { s with rest := s.rest ++ b }

/-- `starM` and `Rx.m`, but `none` as soon as the end of the text is looked at. -/
def starE (f : At → (At → Option (Option At)) → Option (Option At)) : Nat → At → (At → Option (Option At)) → Option (Option At)
  | 0, _, _ => none
  | n + 1, s, k => match f s fun s' => if s.pos < s'.pos then starE f n s' k else some none with
    | none => none
    | some (some x) => some (some x)
    | some none => k s
def Rx.e : Rx → At → (At → Option (Option At)) → Option (Option At)
  | .eps, s, k => k s
  | .set p, s, k => match s.rest with
    | [] => none
    | c :: r => if p c then k { s with prev := some c, pos := s.pos + 1, rest := r } else some none
  | .seq a b, s, k => a.e s fun s => b.e s k
  | .alt a b, s, k => match a.e s k with
    | none => none
    | some (some x) => some (some x)
    | some none => b.e s k
  | .star a, s, k => starE a.e s.rest.length s k
  | .ahead p, s, k => match s.rest with
    | [] => none
    | c :: _ => if p c then k s else some none
  | .notAhead p, s, k => match s.rest with
    | [] => none
    | c :: _ => if p c then some none else k s
  | .behind p, s, k => match s.prev with
    | none => some none
    | some c => if p c then k s else some none
  | .eof, _, _ => none
  | .grp n a, s, k => a.e s fun s' => k { s' with caps := (n, s.rest.take (s'.pos - s.pos)) :: s'.caps }

/-- The same outcome in a longer text. -/
def moreO (b : T) (o : Option At) : Option At := o.map (·.more b)

theorem starE_more {a : Rx} {b : T} (ih : ∀ (s : At) (k : At → Option (Option At)) (k' : At → Option At) (o : Option At),
      (∀ s' o, Reads a s s' → k s' = some o → k' (s'.more b) = moreO b o) → a.e s k = some o → a.m (s.more b) k' = moreO b o) :
    ∀ (n n' : Nat) (s : At) (k : At → Option (Option At)) (k' : At → Option At) (o : Option At), n ≤ n' →
      (∀ s' o, Reads (.star a) s s' → k s' = some o → k' (s'.more b) = moreO b o) → starE a.e n s k = some o → starM a.m n' (s.more b) k' = moreO b o
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, 0, _, _, _, _, hn, _, _ => by omega
  | n + 1, n' + 1, s, k, k', o, hn, hk, h => by
    rw [starE] at h
    rw [starM]
    have key : ∀ o', (a.e s fun s' => if s.pos < s'.pos then starE a.e n s' k else some none) = some o' →
        (a.m (s.more b) fun s' => if (s.more b).pos < s'.pos then starM a.m n' s' k' else none) = moreO b o' := by
      intro o' ho'
      refine ih s _ _ o' (fun s' o1 hr h1 => ?_) ho'
      by_cases hp : s.pos < s'.pos
      · have hp' : (s.more b).pos < (s'.more b).pos := hp
        simp only [hp, if_true] at h1
        simp only [hp', if_true]
        exact starE_more ih n n' s' k k' o1 (by omega) (fun s2 o2 h2 h3 => hk s2 o2 (.round hr hp h2) h3) h1
      · have hp' : ¬(s.more b).pos < (s'.more b).pos := hp
        simp only [hp, if_false] at h1
        cases h1
        simp only [hp', if_false]; rfl
    split at h
    · cases h
    · rename_i x hx; cases h
      rw [key _ hx]; rfl
    · rename_i hx
      rw [key _ hx]
      exact hk s o .done h

/-- A search that never looks at the end of the text has the same outcome in every longer text. -/
theorem e_more {b : T} : ∀ (r : Rx) (s : At) (k : At → Option (Option At)) (k' : At → Option At) (o : Option At),
    (∀ s' o, Reads r s s' → k s' = some o → k' (s'.more b) = moreO b o) → r.e s k = some o → r.m (s.more b) k' = moreO b o
  | .eps, s, k, k', o, hk, h => hk s o .eps h
  | .set p, s, k, k', o, hk, h => by
    rw [Rx.e] at h; rw [Rx.m]
    split at h
    · cases h
    · rename_i c r hr
      have hr' : (s.more b).rest = c :: (r ++ b) := by simp [At.more, hr]
      simp only [hr']
      split at h
      · rename_i hp; simp only [hp, if_true]; exact hk _ o (.set hr hp) h
      · rename_i hp; cases h; simp only [hp, if_false]; rfl
  | .seq x y, s, k, k', o, hk, h => by
    refine e_more x s _ _ o (fun s' o' hr h' => ?_) h
    exact e_more y s' k k' o' (fun s2 o2 h2 h3 => hk s2 o2 (.seq hr h2) h3) h'
  | .alt x y, s, k, k', o, hk, h => by
    rw [Rx.e] at h; rw [Rx.m]
    have h1 := fun o' => e_more x s k k' o' (fun s2 o2 h2 h3 => hk s2 o2 (.left h2) h3)
    have h2 := fun o' => e_more y s k k' o' (fun s2 o2 h2 h3 => hk s2 o2 (.right h2) h3)
    split at h
    · cases h
    · rename_i z hz; cases h; rw [h1 _ hz]; rfl
    · rename_i hz; rw [h1 _ hz]; exact h2 _ h
  | .star a, s, k, k', o, hk, h => by
    rw [Rx.e] at h; rw [Rx.m]
    exact starE_more (e_more a) _ _ s k k' o (by simp [At.more]) hk h
  | .ahead p, s, k, k', o, hk, h => by
    rw [Rx.e] at h; rw [Rx.m]
    split at h
    · cases h
    · rename_i c r hr
      have hr' : (s.more b).rest = c :: (r ++ b) := by simp [At.more, hr]
      simp only [hr']
      split at h
      · rename_i hp; simp only [hp, if_true]; exact hk _ o (.ahead hr hp) h
      · rename_i hp; cases h; simp only [hp, if_false]; rfl
  | .notAhead p, s, k, k', o, hk, h => by
    rw [Rx.e] at h; rw [Rx.m]
    split at h
    · cases h
    · rename_i c r hr
      have hr' : (s.more b).rest = c :: (r ++ b) := by simp [At.more, hr]
      simp only [hr']
      split at h
      · rename_i hp; cases h; simp only [hp, if_true]; rfl
      · rename_i hp; simp only [hp, if_false]
        exact hk _ o (.notAhead fun c' r' h' => by rw [hr] at h'; cases h'; simpa using hp) h
  | .behind p, s, k, k', o, hk, h => by
    rw [Rx.e] at h; rw [Rx.m]
    have hq : (s.more b).prev = s.prev := rfl
    rw [hq]
    cases hr : s.prev with
    | none => rw [hr] at h; cases h; rfl
    | some c =>
      rw [hr] at h
      simp only [] at h ⊢
      split at h
      · rename_i hp; rw [if_pos hp]; exact hk _ o (.behind hr hp) h
      · rename_i hp; cases h; rw [if_neg hp]; rfl
  | .eof, _, _, _, _, _, h => by cases h
  | .grp n a, s, k, k', o, hk, h => by
    refine e_more a s _ _ o (fun s' o' hr h' => ?_) h
    have := hk _ o' (.grp hr) h'
    obtain ⟨j, h1, h2, h3, _⟩ := reads_fwd hr
    have e1 : (s.more b).rest.take ((s'.more b).pos - (s.more b).pos) = s.rest.take (s'.pos - s.pos) := by
      show (s.rest ++ b).take (s'.pos - s.pos) = _
      rw [List.take_append_of_le_length (by omega)]
    rw [e1]; exact this

theorem more_nil (s : At) : s.more [] = s := by simp [At.more]

/-- The outcome of `match` in a text is that in every longer one, if the end of the text was not looked at. -/
theorem m_more (r : Rx) (s : At) (o : Option At) (b : T) (h : r.e s (fun s => some (some s)) = some o) : r.m s some = o ∧ r.m (s.more b) some = moreO b o := by
  refine ⟨?_, e_more r s _ _ o (fun s' o' _ h' => by cases h'; rfl) h⟩
  have := e_more (b := []) r s _ some o (fun s' o' _ h' => by cases h'; rfl) h
  rw [more_nil] at this
  rw [this]; cases o <;> simp [moreO, more_nil]

/-! ### The place does not matter -/

def At.shift (d : Nat) (s : At) : At := { s with pos := s.pos + d }

theorem starM_shift {a : Rx} (d : Nat) (ih : ∀ (s : At) (k : At → Option At), a.m (s.shift d) k = a.m s fun s' => k (s'.shift d)) :
    ∀ (n : Nat) (s : At) (k : At → Option At), starM a.m n (s.shift d) k = starM a.m n s fun s' => k (s'.shift d)
  | 0, _, _ => rfl
  | n + 1, s, k => by
    rw [starM, starM, ih]
    have : (fun s' : At => if (s.shift d).pos < (s'.shift d).pos then starM a.m n (s'.shift d) k else none) =
        fun s' => if s.pos < s'.pos then starM a.m n s' (fun s' => k (s'.shift d)) else none := by
      funext s'
      have e : ((s.shift d).pos < (s'.shift d).pos) = (s.pos < s'.pos) := by simp [At.shift]
      rw [starM_shift d ih n s' k]; simp only [e]
    rw [this]

theorem m_shift (d : Nat) : ∀ (r : Rx) (s : At) (k : At → Option At), r.m (s.shift d) k = r.m s fun s' => k (s'.shift d)
  | .eps, _, _ => rfl
  | .set p, s, k => by
    simp only [Rx.m]
    show (match s.rest with | [] => none | c :: r => _) = _
    cases s.rest with
    | nil => rfl
    | cons c r =>
      have e : s.pos + d + 1 = s.pos + 1 + d := by omega
      simp only [At.shift, e]
  | .seq a b, s, k => by
    rw [Rx.m, m_shift d a, Rx.m]; congr 1; funext s'; exact m_shift d b s' k
  | .alt a b, s, k => by rw [Rx.m, m_shift d a, m_shift d b, Rx.m]
  | .star a, s, k => starM_shift d (m_shift d a) _ s k
  | .ahead p, s, k => by simp only [Rx.m]; show (match s.rest with | [] => none | c :: r => _) = _; cases s.rest <;> rfl
  | .notAhead p, s, k => by simp only [Rx.m]; show (match s.rest with | [] => _ | c :: r => _) = _; cases s.rest <;> rfl
  | .behind p, s, k => by simp only [Rx.m]; show (match s.prev with | none => none | some c => _) = _; cases s.prev <;> rfl
  | .eof, _, _ => rfl
  | .grp n a, s, k => by
    rw [Rx.m, m_shift d a, Rx.m]; congr 1; funext s'
    have : (s'.shift d).pos - (s.shift d).pos = s'.pos - s.pos := by simp only [At.shift]; omega
    rw [this]; rfl

end PyLean.TextLibs.Hp
