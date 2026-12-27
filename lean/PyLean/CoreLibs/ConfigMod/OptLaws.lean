import PyLean.CoreLibs.ConfigMod.RxLaws

/-! What `OPTCRE`, `OPTCRE_NV` and the expressions made from other delimiters match, said without an expression. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- The delimiters as the expression has them: without any, the empty text is one. -/
def alts (ds : List PStr) : List PStr := if ds = [] then [[]] else ds
/-- A delimiter begins here. -/
def delimAt (ds : List PStr) (s : PStr) : Bool := (alts ds).any (·.isPrefixOf s)
theorem delimRx_m {A : Type} (ds : List PStr) (s : Pos) (k : Pos → Option A) :
    (delimRx ds).m s k = (alts ds).findSome? fun d => if d.isPrefixOf s.rest then k (adv s d.length) else none := by
  unfold delimRx alts
  cases ds with
  | nil => simp [oneOf, eps_m, adv_zero]
  | cons d ds =>
    rw [oneOf_m _ _ _ (by simp), List.findSome?_map]
    simp only [reduceCtorEq, ite_false]
    congr 1; funext d; exact lit_m d s k
theorem nla_m {A : Type} (ds : List PStr) (s : Pos) (k : Pos → Option A) : (Rx.nla (delimRx ds)).m s k = if delimAt ds s.rest then none else k s := by
  simp only [Rx.m]
  rw [delimRx_m]
  unfold delimAt
  cases h : (alts ds).any (·.isPrefixOf s.rest) with
  | true =>
    obtain ⟨d, h1, h2⟩ := List.any_eq_true.1 h
    cases g : (alts ds).findSome? fun d => if d.isPrefixOf s.rest then some () else none with
    | some _ => rfl
    | none =>
      have := List.findSome?_eq_none_iff.1 g d h1
      simp [h2] at this
  | false =>
    have : ((alts ds).findSome? fun d => if d.isPrefixOf s.rest then some () else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro d hd
      have := List.any_eq_false.1 h d hd
      simp [this]
    rw [this]; rfl
/-- The first character is one of a word, or of a gap. -/
def wordAt (ds : List PStr) (s : PStr) : Bool := !delimAt ds s && (match s with | c :: _ => !isS c | [] => false)
def gapAt (ds : List PStr) (s : PStr) : Bool := !delimAt ds s && (match s with | c :: _ => isS c | [] => false)
theorem word_step (ds : List PStr) : Step (wordCh ds) (wordAt ds) := by
  refine ⟨by simp [wordAt], fun s k => ?_⟩
  unfold wordCh wordAt
  rw [seq_m, nla_m]
  obtain ⟨pos, rest, caps⟩ := s
  cases h : delimAt ds rest <;> cases rest <;> simp [nonspace, Rx.m, adv]
theorem gap_step (ds : List PStr) : Step (gapCh ds) (gapAt ds) := by
  refine ⟨by simp [gapAt], fun s k => ?_⟩
  unfold gapCh gapAt
  rw [seq_m, nla_m]
  obtain ⟨pos, rest, caps⟩ := s
  cases h : delimAt ds rest <;> cases rest <;> simp [space, Rx.m, adv]
theorem plus_m {r : Rx} {q : PStr → Bool} (h : Step r q) {A : Type} (s : Pos) (k : Pos → Option A) :
    (plus r).m s k = if q s.rest then downFrom (fun i => k (adv s (i + 1))) (runLen q s.rest - 1) else none := by
  unfold plus
  rw [seq_m, h.2]
  split
  · next g =>
    rw [star_m h]
    obtain ⟨pos, rest, caps⟩ := s
    cases rest with
    | nil => rw [h.1] at g; cases g
    | cons c t =>
      simp only [adv, List.drop_succ_cons, List.drop_zero, runLen, g, ite_true, Nat.add_sub_cancel]
      congr 1; funext i; simp [Nat.add_assoc, Nat.add_comm 1]
  · rfl

/-- How far there is no delimiter. -/
def free (ds : List PStr) (s : PStr) : Nat := runLen (fun t => !delimAt ds t && t.length != 0) s
/-- Where the option ends: before the white space in front of the first delimiter, or at the end of the text. -/
def optEnd (ds : List PStr) (s : PStr) : Nat := (rstrip (s.take (free ds s))).length

theorem free_nil (ds : List PStr) : free ds [] = 0 := rfl
theorem free_cons (ds : List PStr) (c : Nat) (s : PStr) : free ds (c :: s) = if delimAt ds (c :: s) then 0 else free ds s + 1 := by
  unfold free; rw [runLen]; cases delimAt ds (c :: s) <;> simp
theorem dropWhile_nil (p : Nat → Bool) : ∀ s : PStr, s.dropWhile p = [] ↔ ∀ c ∈ s, p c = true
  | [] => by simp
  | c :: s => by by_cases h : p c <;> simp [h, dropWhile_nil p s]
theorem rstrip_nil : rstrip [] = [] := rfl
theorem rstrip_all (s : PStr) (h : ∀ c ∈ s, isS c = true) : rstrip s = [] := by
  unfold rstrip
  rw [(dropWhile_nil _ _).2 (by simpa using h)]; rfl
theorem rstrip_append (a b : PStr) (h : rstrip b ≠ []) : rstrip (a ++ b) = a ++ rstrip b := by
  unfold rstrip at *
  rw [List.reverse_append, List.dropWhile_append]
  have : (b.reverse.dropWhile isS).isEmpty = false := by
    cases g : b.reverse.dropWhile isS with
    | nil => rw [g] at h; exact absurd rfl h
    | cons => rfl
  simp [this]
theorem rstrip_word (a : PStr) (c : Nat) (h : isS c = false) : rstrip (a ++ [c]) = a ++ [c] := by simp [rstrip, h]
theorem rstrip_append_word (a b : PStr) (h : a ≠ []) (g : isS (a.getLast h) = false) : rstrip (a ++ b) = a ++ rstrip b := by
  by_cases e : rstrip b = []
  · rw [e, List.append_nil]
    have hb : ∀ c ∈ b.reverse, isS c = true := by
      unfold rstrip at e
      rw [List.reverse_eq_nil_iff, dropWhile_nil] at e; exact e
    unfold rstrip
    rw [List.reverse_append, List.dropWhile_append, (dropWhile_nil _ _).2 hb]
    obtain ⟨a', c, rfl⟩ : ∃ a' c, a = a' ++ [c] := ⟨a.dropLast, a.getLast h, (List.dropLast_concat_getLast h).symm⟩
    simp at g; simp [g]
  · exact rstrip_append a b e
theorem getLast_app (l a b : PStr) (e : l = a ++ b) (ne : l ≠ []) (hb : b ≠ []) : l.getLast ne ∈ b := by
  subst e; rw [List.getLast_append_of_ne_nil _ hb]; exact List.getLast_mem _
theorem free_drop (ds : List PStr) : ∀ (s : PStr) (i : Nat), i ≤ free ds s → free ds (s.drop i) = free ds s - i
  | s, 0, _ => by simp
  | [], i + 1, h => by simp [free_nil] at h
  | c :: s, i + 1, h => by
    rw [free_cons] at h ⊢
    split at h
    · omega
    · next g => simp only [g, ite_false, Bool.false_eq_true, List.drop_succ_cons]; rw [free_drop ds s i (by omega)]; omega
theorem run_free (ds : List PStr) (p : Nat → Bool) : ∀ s : PStr, runLen (fun s => !delimAt ds s && (match s with | c :: _ => p c | [] => false)) s ≤ free ds s ∧
    ∀ c ∈ s.take (runLen (fun s => !delimAt ds s && (match s with | c :: _ => p c | [] => false)) s), p c = true
  | [] => by simp [runLen]
  | c :: s => by
    have ih := run_free ds p s
    rw [free_cons]; unfold runLen
    cases h : delimAt ds (c :: s) <;> cases g : p c <;> simp [h, g]
    exact ⟨ih.1, ih.2⟩
/-- The gaps and words after the first word: with a place where no word goes on, the greedy way ends where the option ends. -/
theorem words_top {A : Type} (ds : List PStr) (k : Pos → Option A) (r : A) : ∀ (n : Nat) (s : Pos), s.rest.length < n → wordAt ds s.rest = false →
    k (adv s (optEnd ds s.rest)) = some r →
    starM (Rx.seq (plus (gapCh ds)) (plus (wordCh ds))).m n s k = some r
  | 0, _, h, _, _ => by omega
  | n + 1, s, hn, hw, hk => by
    unfold starM
    rw [seq_m, plus_m (gap_step ds)]
    by_cases hg : gapAt ds s.rest = true
    · rw [if_pos hg]
      have G := run_free ds isS s.rest
      have G0 := runLen_end (gapAt ds) (gap_step ds).1 s.rest
      change runLen (gapAt ds) s.rest ≤ _ ∧ ∀ c ∈ s.rest.take (runLen (gapAt ds) s.rest), _ at G
      have Gp : 1 ≤ runLen (gapAt ds) s.rest := by
        cases hr : s.rest with
        | nil => rw [hr, (gap_step ds).1] at hg; cases hg
        | cons c t => rw [hr] at hg; simp [runLen, hg]
      have Gl := runLen_le (gapAt ds) s.rest
      generalize hgl : runLen (gapAt ds) s.rest = g at G G0 Gp Gl
      -- after fewer characters than the gap has, the next one is white
      have low : ∀ i, i + 1 < g → wordAt ds (s.rest.drop (i + 1)) = false := by
        intro i hi
        have := runLen_at (gapAt ds) s.rest (i + 1) (by omega)
        unfold gapAt at this; unfold wordAt
        cases hd : s.rest.drop (i + 1) with
        | nil => simp
        | cons c t => rw [hd] at this; simp at this; simp [this]
      by_cases hww : wordAt ds (s.rest.drop g) = true
      · -- a gap and a word
        have : downFrom (fun i => (plus (wordCh ds)).m (adv s (i + 1)) fun s' => if s'.pos = s.pos then none else
            starM (Rx.seq (plus (gapCh ds)) (plus (wordCh ds))).m n s' k) (g - 1) = some r := by
          refine downFrom_top _ _ _ ?_
          rw [plus_m (word_step ds), show g - 1 + 1 = g by omega, if_pos (show wordAt ds (adv s g).rest = true from hww),
            show (adv s g).rest = s.rest.drop g from rfl]
          simp only [adv] at *
          have F := run_free ds (fun c => !isS c) (s.rest.drop g)
          have F0 := runLen_end (wordAt ds) (word_step ds).1 (s.rest.drop g)
          change runLen (wordAt ds) (s.rest.drop g) ≤ _ ∧ ∀ c ∈ (s.rest.drop g).take (runLen (wordAt ds) (s.rest.drop g)), _ at F
          have Fp : 1 ≤ runLen (wordAt ds) (s.rest.drop g) := by
            cases hr : s.rest.drop g with
            | nil => rw [hr, (word_step ds).1] at hww; cases hww
            | cons c t => rw [hr] at hww; simp [runLen, hww]
          have Fl := runLen_le (wordAt ds) (s.rest.drop g)
          generalize hwl : runLen (wordAt ds) (s.rest.drop g) = w at F F0 Fp Fl
          refine downFrom_top _ _ _ ?_
          rw [show w - 1 + 1 = w by omega]
          simp only [List.drop_drop, List.length_drop] at *
          rw [if_neg (by omega)]
          refine words_top ds k r n _ ?_ F0 ?_
          · simp only [List.length_drop]; omega
          · simp only [adv, List.drop_drop]
            have fg := free_drop ds s.rest g G.1
            have G1 := G.1
            have F1 := F.1
            have fr := free_drop ds s.rest (g + w) (by omega)
            have key : optEnd ds s.rest = g + w + optEnd ds (s.rest.drop (g + w)) := by
              unfold optEnd
              have split : s.rest.take (free ds s.rest) = s.rest.take (g + w) ++ (s.rest.drop (g + w)).take (free ds (s.rest.drop (g + w))) := by
                rw [fr, List.take_drop, show g + w + (free ds s.rest - (g + w)) = free ds s.rest by omega]
                conv => lhs; rw [← List.take_append_drop (g + w) (s.rest.take (free ds s.rest))]
                rw [List.take_take, Nat.min_eq_left (show g + w ≤ free ds s.rest by omega)]
              have ne : s.rest.take (g + w) ≠ [] := by
                intro e; have := congrArg List.length e; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega
              rw [split, rstrip_append_word _ _ ne, List.length_append, List.length_take, Nat.min_eq_left (by omega)]
              have : (s.rest.take (g + w)).getLast ne ∈ (s.rest.drop g).take w := by
                have e : s.rest.take (g + w) = s.rest.take g ++ (s.rest.drop g).take w := List.take_add
                have ne2 : (s.rest.drop g).take w ≠ [] := by
                  intro e; have := congrArg List.length e; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega
                exact getLast_app _ _ _ e ne ne2
              simpa using F.2 _ this
            rw [key] at hk
            simpa [Nat.add_assoc] using hk
        rw [this]; rfl
      · -- the gap is the end
        have none_ : downFrom (fun i => (plus (wordCh ds)).m (adv s (i + 1)) fun s' => if s'.pos = s.pos then none else
            starM (Rx.seq (plus (gapCh ds)) (plus (wordCh ds))).m n s' k) (g - 1) = none := by
          refine downFrom_none _ _ fun i hi => ?_
          rw [plus_m (word_step ds), if_neg]
          show ¬ wordAt ds (s.rest.drop (i + 1)) = true
          by_cases e : i + 1 = g
          · rw [e]; exact hww
          · rw [low i (by omega)]; simp
        rw [none_, Option.none_or]
        have fg : free ds s.rest = g := by
          have := free_drop ds s.rest g G.1
          have z : free ds (s.rest.drop g) = 0 := by
            cases hd : s.rest.drop g with
            | nil => rfl
            | cons c t =>
              rw [hd] at G0 hww
              rw [free_cons]
              cases h : delimAt ds (c :: t) <;> simp [gapAt, wordAt, h] at G0 hww ⊢
              simp [G0] at hww
          omega
        have : optEnd ds s.rest = 0 := by
          unfold optEnd; rw [fg, rstrip_all _ G.2]; rfl
        rw [this, adv_zero] at hk; exact hk
    · rw [if_neg hg, Option.none_or]
      have : free ds s.rest = 0 := by
        cases hd : s.rest with
        | nil => rfl
        | cons c t =>
          rw [hd] at hg hw
          rw [free_cons]
          cases h : delimAt ds (c :: t) <;> simp [gapAt, wordAt, h] at hg hw ⊢
          simp [hg] at hw
      have : optEnd ds s.rest = 0 := by unfold optEnd; rw [this]; rfl
      rw [this, adv_zero] at hk; exact hk
/-- The option, when what follows succeeds at its end. -/
theorem option_top {A : Type} (ds : List PStr) (k : Pos → Option A) (r : A) (s : Pos)
    (hk : k { adv s (optEnd ds s.rest) with caps := ("option", s.rest.take (optEnd ds s.rest)) :: s.caps } = some r) : (optionRx ds).m s k = some r := by
  unfold optionRx
  rw [grp_m, seq_m, star_m (word_step ds)]
  refine downFrom_top _ _ _ ?_
  have F := run_free ds (fun c => !isS c) s.rest
  have F0 := runLen_end (wordAt ds) (word_step ds).1 s.rest
  change runLen (wordAt ds) s.rest ≤ _ ∧ ∀ c ∈ s.rest.take (runLen (wordAt ds) s.rest), _ at F
  have Fl := runLen_le (wordAt ds) s.rest
  generalize runLen (wordAt ds) s.rest = w at F F0 Fl
  rw [Rx.m]
  refine words_top ds _ r _ _ (by omega) F0 ?_
  have key : optEnd ds s.rest = w + optEnd ds (s.rest.drop w) := by
    by_cases hw : w = 0
    · subst hw; simp
    · have fr := free_drop ds s.rest w F.1
      have F1 := F.1
      unfold optEnd
      have split : s.rest.take (free ds s.rest) = s.rest.take w ++ (s.rest.drop w).take (free ds (s.rest.drop w)) := by
        rw [fr, List.take_drop, show w + (free ds s.rest - w) = free ds s.rest by omega]
        conv => lhs; rw [← List.take_append_drop w (s.rest.take (free ds s.rest))]
        rw [List.take_take, Nat.min_eq_left (show w ≤ free ds s.rest by omega)]
      have ne : s.rest.take w ≠ [] := by
        intro e; have := congrArg List.length e; simp only [List.length_take, List.length_drop, List.length_nil] at this; omega
      rw [split, rstrip_append_word _ _ ne, List.length_append, List.length_take, Nat.min_eq_left (by omega)]
      simpa using F.2 _ (List.getLast_mem ne)
  simp only [adv, List.drop_drop, Nat.add_assoc, ← key, Nat.add_sub_cancel_left] at hk ⊢
  exact hk

/-! ### After the option -/

/-- The first of the delimiters that begins here. -/
def firstDelim (ds : List PStr) (s : PStr) : PStr := ((alts ds).find? (·.isPrefixOf s)).getD []
/-- How many characters of white space come after the option before the delimiter: the largest number after which one begins. -/
def lastGap (ds : List PStr) (s : PStr) : Nat → Nat
  | 0 => 0
  | n + 1 => if delimAt ds (s.drop (n + 1)) then n + 1 else lastGap ds s n
theorem lastGap_spec (ds : List PStr) (s : PStr) : ∀ n i, i ≤ n → delimAt ds (s.drop i) = true →
    delimAt ds (s.drop (lastGap ds s n)) = true ∧ lastGap ds s n ≤ n ∧ ∀ j, lastGap ds s n < j → j ≤ n → delimAt ds (s.drop j) = false
  | 0, i, h, g => by obtain rfl : i = 0 := by omega
                     exact ⟨g, Nat.le_refl _, fun j h1 h2 => by simp [lastGap] at h1; omega⟩
  | n + 1, i, h, g => by
    unfold lastGap
    by_cases e : delimAt ds (s.drop (n + 1)) = true
    · simp only [e, ite_true]; exact ⟨trivial, Nat.le_refl _, fun j h1 h2 => by omega⟩
    · have : i ≤ n := by
        by_cases q : i = n + 1
        · subst q; exact absurd g e
        · omega
      obtain ⟨h1, h2, h3⟩ := lastGap_spec ds s n i this g
      simp only [e, Bool.false_eq_true, ite_false]
      refine ⟨h1, by omega, fun j h4 h5 => ?_⟩
      by_cases q : j = n + 1
      · subst q; simpa using e
      · exact h3 j h4 (by omega)
theorem delimRx_none {A : Type} (ds : List PStr) (s : Pos) (k : Pos → Option A) (h : delimAt ds s.rest = false) : (delimRx ds).m s k = none := by
  rw [delimRx_m, List.findSome?_eq_none_iff]
  intro d hd
  have := List.any_eq_false.1 h d hd
  simp [this]
theorem delimRx_top {A : Type} (ds : List PStr) (s : Pos) (k : Pos → Option A) (r : A) (h : delimAt ds s.rest = true)
    (hk : k (adv s (firstDelim ds s.rest).length) = some r) : (delimRx ds).m s k = some r := by
  rw [delimRx_m]
  unfold delimAt at h; unfold firstDelim at hk
  generalize alts ds = l at *
  induction l with
  | nil => simp at h
  | cons d l ih =>
    rw [List.findSome?_cons]
    by_cases g : d.isPrefixOf s.rest = true
    · simp only [g, List.find?_cons_of_pos, Option.getD_some] at hk ⊢; simp [hk]
    · simp only [g, List.find?_cons_of_neg, Bool.false_eq_true, ite_false, not_false_eq_true] at hk ⊢
      exact ih (by simpa [g] using h) hk
theorem noNl_all : ∀ s : PStr, 10 ∉ s → s.takeWhile (fun c => c != 10) = s
  | [], _ => rfl
  | c :: s, h => by
    have h1 : c ≠ 10 := fun e => h (by simp [e])
    simp [h1, noNl_all s fun m => h (by simp [m])]
theorem lstrip_drop : ∀ s : PStr, s.drop (s.takeWhile isS).length = lstrip s
  | [] => rfl
  | c :: s => by by_cases h : isS c <;> simp [lstrip, h]; exact lstrip_drop s
/-- `\s*(?P<value>.*)` and what follows, in a text without a newline. -/
theorem value_top {A : Type} (s : Pos) (k : Pos → Option A) (r : A) (h : 10 ∉ s.rest)
    (hk : k { pos := s.pos + s.rest.length, rest := [], caps := ("value", lstrip s.rest) :: s.caps } = some r) :
    (Rx.star space).m s (fun s => (Rx.grp "value" (.star dot)).m s k) = some r := by
  unfold space dot
  rw [star_sat]
  refine downFrom_top _ _ _ ?_
  rw [grp_m, star_sat]
  refine downFrom_top _ _ _ ?_
  have h1 : 10 ∉ lstrip s.rest := by rw [← lstrip_drop]; exact fun m => h (List.mem_of_mem_drop m)
  have h2 := List.takeWhile_prefix isS (l := s.rest)
  have h3 := h2.length_le
  have h4 := congrArg List.length (lstrip_drop s.rest)
  simp only [adv, lstrip_drop, noNl_all _ h1, List.drop_length, Nat.add_sub_cancel_left, List.take_length]
  rw [List.length_drop] at h4
  rw [← h4, Nat.add_assoc, Nat.add_sub_cancel' h3]
  exact hk
/-- What the expressions give for a line. -/
def optScan (ds : List PStr) (nv : Bool) (s : PStr) : Option (PStr × Option PStr × Option PStr) :=
  if delimAt ds (s.drop (free ds s)) then
    let t := s.drop (optEnd ds s)
    let u := t.drop (lastGap ds t (t.takeWhile isS).length)
    some (s.take (optEnd ds s), some (firstDelim ds u), some (lstrip (u.drop (firstDelim ds u).length)))
  else if nv then some (rstrip s, none, none) else none
theorem rstrip_len (s : PStr) : (rstrip s).length ≤ s.length := by
  unfold rstrip; rw [List.length_reverse]; have := (List.dropWhile_suffix isS (l := s.reverse)).length_le; simpa using this
theorem rstrip_split (s : PStr) : ∃ w, s = rstrip s ++ w ∧ ∀ c ∈ w, isS c = true := by
  refine ⟨(s.reverse.takeWhile isS).reverse, ?_, ?_⟩
  · unfold rstrip; rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro c hc
    have := List.all_takeWhile (p := isS) (l := s.reverse)
    rw [List.all_eq_true] at this
    exact this c (by simpa using hc)
theorem take_len : ∀ s e t : PStr, s = e ++ t → s.take e.length = e := by rintro _ e t rfl; simp
theorem rstrip_take (s : PStr) : s.take (rstrip s).length = rstrip s := by
  obtain ⟨w, h, _⟩ := rstrip_split s
  exact take_len _ _ _ h
theorem white_len (a b : PStr) (h : ∀ c ∈ a, isS c = true) : a.length ≤ ((a ++ b).takeWhile isS).length := by
  rw [List.takeWhile_append_of_pos h]; simp
/-- Between the end of the option and the first delimiter there is only white space. -/
theorem gap_white (ds : List PStr) (s : PStr) : ∃ g t, s.drop (optEnd ds s) = g ++ t ∧ optEnd ds s + g.length = free ds s ∧ (∀ c ∈ g, isS c = true) ∧
    t = s.drop (free ds s) := by
  have hf : free ds s ≤ s.length := runLen_le _ _
  obtain ⟨w, h, hw⟩ := rstrip_split (s.take (free ds s))
  have hl := congrArg List.length h
  rw [List.length_append, List.length_take, Nat.min_eq_left hf] at hl
  refine ⟨w, s.drop (free ds s), ?_, by unfold optEnd; omega, hw, rfl⟩
  have key : s = rstrip (s.take (free ds s)) ++ (w ++ s.drop (free ds s)) := by rw [← List.append_assoc, ← h, List.take_append_drop]
  have : ∀ e t, s = e ++ t → s.drop e.length = t := by rintro e t rfl; simp
  exact this _ _ key
theorem firstDelim_prefix (ds : List PStr) (s : PStr) : ∃ t, s = firstDelim ds s ++ t := by
  unfold firstDelim
  cases hf : (alts ds).find? (·.isPrefixOf s) with
  | none => exact ⟨s, rfl⟩
  | some d =>
    have hp : d.isPrefixOf s = true := by have := List.find?_some hf; exact this
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp; exact ⟨t, ht.symm⟩
theorem take_first (ds : List PStr) (s : PStr) : s.take (firstDelim ds s).length = firstDelim ds s := by
  obtain ⟨t, h⟩ := firstDelim_prefix ds s
  exact take_len _ _ _ h
/-- The delimiter and the value, from a place where only white space is before a delimiter. -/
theorem tail_top {A : Type} (ds : List PStr) (s : Pos) (k : Pos → Option A) (r : A) (i L : Nat) (u : PStr) (h : 10 ∉ s.rest)
    (hi : i ≤ (s.rest.takeWhile isS).length) (hd : delimAt ds (s.rest.drop i) = true) (hL : L = lastGap ds s.rest (s.rest.takeWhile isS).length) (hu : u = s.rest.drop L)
    (hk : k { pos := s.pos + L + (firstDelim ds u).length + (u.drop (firstDelim ds u).length).length, rest := [], caps := ("value", lstrip (u.drop (firstDelim ds u).length)) :: ("vi", firstDelim ds u) :: s.caps } = some r) :
    (Rx.star space).m s (fun s => (Rx.grp "vi" (delimRx ds)).m s fun s => (Rx.star space).m s fun s => (Rx.grp "value" (.star dot)).m s k) = some r := by
  obtain ⟨L1, L2, L3⟩ := lastGap_spec ds s.rest _ _ hi hd
  rw [← hL] at L1 L2 L3
  rw [← hu] at L1
  conv => lhs; unfold space
  rw [star_sat]
  refine downFrom_at _ L _ ?_ _ L2 ?_
  · rw [grp_m]
    have e : (adv s L).rest = u := hu.symm
    refine delimRx_top ds _ _ _ (by rw [e]; exact L1) ?_
    rw [e]
    refine value_top _ _ _ ?_ ?_
    · show 10 ∉ ((s.rest.drop L).drop _)
      exact fun m => h (List.mem_of_mem_drop (List.mem_of_mem_drop m))
    · simp only [adv, ← hu, Nat.add_sub_cancel_left, take_first]
      exact hk
  · intro j h5 h6
    rw [grp_m]
    exact delimRx_none ds _ _ (L3 j h5 h6)
theorem optRx_scan (ds : List PStr) (s : PStr) (h : 10 ∉ s) (hd : delimAt ds (s.drop (free ds s)) = true) :
    optMatch ds false s = optScan ds false s := by
  obtain ⟨g, t, h1, h2, h3, h4⟩ := gap_white ds s
  have hg : g.length ≤ ((s.drop (optEnd ds s)).takeWhile isS).length := by rw [h1]; exact white_len g t h3
  have hdg : delimAt ds ((s.drop (optEnd ds s)).drop g.length) = true := by rw [h1]; simpa [h4] using hd
  unfold optMatch optScan Rx.match_ optRx
  rw [if_pos hd]
  simp only [Bool.false_eq_true, ite_false, seq_m]
  rw [option_top ds _ _ ⟨0, s, []⟩ (tail_top ds _ _ _ g.length _ _ (fun m => h (List.mem_of_mem_drop m)) hg hdg rfl rfl (by rw [eol_m, if_pos (Or.inl rfl)]))]
  simp [List.lookup, adv]

/-! ### A text without a delimiter, and `OPTCRE_NV` -/

/-- If nothing after `r` succeeds, `r` does not. -/
theorem m_none {A : Type} : ∀ (r : Rx) (s : Pos) (k : Pos → Option A), (∀ s' : Pos, s'.rest <:+ s.rest → k s' = none) → r.m s k = none
  | .eps, s, k, h => h s (List.suffix_refl _)
  | .sat p, s, k, h => by
    obtain ⟨pos, rest, caps⟩ := s
    cases rest with
    | nil => rfl
    | cons c t =>
      simp only [Rx.m]; split
      · exact h _ (List.suffix_cons c t)
      · rfl
  | .seq a b, s, k, h => m_none a s _ fun s' hs => m_none b s' k fun s'' hs' => h s'' (hs'.trans hs)
  | .alt a b, s, k, h => by rw [alt_m, m_none a s k h, m_none b s k h]; rfl
  | .grp n r, s, k, h => m_none r s _ fun s' hs => h _ hs
  | .bol, s, k, h => by rw [bol_m]; split; exact h s (List.suffix_refl _); rfl
  | .eol, s, k, h => by rw [eol_m]; split; exact h s (List.suffix_refl _); rfl
  | .nla r, s, k, h => by simp only [Rx.m]; split; rfl; exact h s (List.suffix_refl _)
  | .star r, s, k, h => by
    rw [Rx.m]
    have : ∀ n s, (∀ s' : Pos, s'.rest <:+ s.rest → k s' = none) → starM r.m n s k = none := by
      intro n
      induction n with
      | zero => intro s h; exact h s (List.suffix_refl _)
      | succ n ih =>
        intro s h
        unfold starM
        rw [m_none r s _ fun s' hs => ?_, h s (List.suffix_refl _)]; rfl
        split
        · rfl
        · exact ih s' fun s'' hs' => h s'' (hs'.trans hs)
    exact this _ s h
theorem no_delim (ds : List PStr) (s : PStr) (h : delimAt ds (s.drop (free ds s)) = false) : free ds s = s.length ∧ ∀ t, t <:+ s → delimAt ds t = false := by
  have e := runLen_end (fun t => !delimAt ds t && t.length != 0) (by simp) s
  change (!delimAt ds (s.drop (free ds s)) && (s.drop (free ds s)).length != 0) = false at e
  have l : free ds s ≤ s.length := runLen_le _ _
  simp only [h, Bool.not_false, Bool.true_and, List.length_drop, bne_eq_false_iff_eq] at e
  have l' : free ds s = s.length := by omega
  refine ⟨l', ?_⟩
  rintro t ⟨a, rfl⟩
  by_cases g : t = []
  · subst g; rw [l', List.drop_length] at h; exact h
  · have := runLen_at (fun t => !delimAt ds t && t.length != 0) (a ++ t) a.length (by
      change _ < free ds (a ++ t); rw [l']; simp; exact List.length_pos_iff.2 g)
    simp at this; simpa using this.1
theorem optRx_none (ds : List PStr) (s : PStr) (hd : delimAt ds (s.drop (free ds s)) = false) : optMatch ds false s = none := by
  have h := (no_delim ds s hd).2
  unfold optMatch Rx.match_ optRx
  simp only [Bool.false_eq_true, ite_false]
  rw [seq_m, m_none, Option.map_none]
  intro s1 h1
  rw [seq_m, m_none]
  intro s2 h2
  rw [seq_m, grp_m]
  exact delimRx_none ds _ _ (h _ (h2.trans h1))
theorem white_end (s T : PStr) (j : Nat) (hs : rstrip s = s) (hT : T <:+ s) (hj : j ≤ (T.takeWhile isS).length) (h0 : 0 < j) : T.drop j ≠ [] := by
  intro e
  have l : T.length ≤ j := List.drop_eq_nil_iff.1 e
  have p := List.takeWhile_prefix isS (l := T)
  have : T.takeWhile isS = T := p.eq_of_length (by have := p.length_le; omega)
  have w : ∀ c ∈ T, isS c = true := by
    have := List.all_takeWhile (p := isS) (l := T)
    rw [List.all_eq_true] at this
    rename_i e2; rw [e2] at this; exact this
  obtain ⟨a, rfl⟩ := hT
  have ne : T ≠ [] := by rintro rfl; simp at hj; omega
  have q : rstrip (a ++ T) = rstrip a := by
    unfold rstrip
    rw [List.reverse_append, List.dropWhile_append, (dropWhile_nil _ _).2 (by simpa using w)]; simp
  rw [q] at hs
  have := congrArg List.length hs
  have r := rstrip_len a
  have := List.length_pos_iff.2 ne
  simp at *; omega
theorem tail_nv {A : Type} (ds : List PStr) (s : Pos) (k : Pos → Option A) (r : A) (i L : Nat) (u : PStr) (h : 10 ∉ s.rest)
    (he : ∀ j, 0 < j → j ≤ (s.rest.takeWhile isS).length → s.rest.drop j ≠ [])
    (hi : i ≤ (s.rest.takeWhile isS).length) (hd : delimAt ds (s.rest.drop i) = true) (hL : L = lastGap ds s.rest (s.rest.takeWhile isS).length) (hu : u = s.rest.drop L)
    (hk : k { pos := s.pos + L + (firstDelim ds u).length + (u.drop (firstDelim ds u).length).length, rest := [], caps := ("value", lstrip (u.drop (firstDelim ds u).length)) :: ("vi", firstDelim ds u) :: s.caps } = some r) :
    (Rx.star space).m s (fun s => (Rx.alt (.seq (.grp "vi" (delimRx ds)) (.seq (.star space) (.grp "value" (.star dot)))) .eps).m s fun s => Rx.eol.m s k) = some r := by
  obtain ⟨L1, L2, L3⟩ := lastGap_spec ds s.rest _ _ hi hd
  rw [← hL] at L1 L2 L3
  rw [← hu] at L1
  conv => lhs; unfold space
  rw [star_sat]
  refine downFrom_at _ L _ ?_ _ L2 ?_
  · have e : (adv s L).rest = u := hu.symm
    rw [alt_m, seq_m, grp_m, delimRx_top ds _ _ r (by rw [e]; exact L1) ?_]
    · rfl
    rw [e, seq_m]
    refine value_top _ _ _ ?_ ?_
    · show 10 ∉ ((s.rest.drop L).drop _)
      exact fun m => h (List.mem_of_mem_drop (List.mem_of_mem_drop m))
    · simp only [adv, ← hu, Nat.add_sub_cancel_left, take_first]
      rw [eol_m, if_pos (Or.inl rfl)]
      exact hk
  · intro j h5 h6
    rw [alt_m, seq_m, grp_m, delimRx_none ds _ _ (L3 j h5 h6), eps_m, eol_m, if_neg]
    · rfl
    · simp only [adv, not_or]
      exact ⟨he j (by omega) h6, fun e => h (List.mem_of_mem_drop (by rw [e]; simp))⟩
theorem optNv_scan (ds : List PStr) (s : PStr) (h : 10 ∉ s) (hs : rstrip s = s) : optMatch ds true s = optScan ds true s := by
  unfold optMatch optScan Rx.match_ optNvRx
  simp only [ite_true, seq_m]
  cases hd : delimAt ds (s.drop (free ds s)) with
  | true =>
    simp only [ite_true]
    obtain ⟨g, t, h1, h2, h3, h4⟩ := gap_white ds s
    have hg : g.length ≤ ((s.drop (optEnd ds s)).takeWhile isS).length := by rw [h1]; exact white_len g t h3
    have hdg : delimAt ds ((s.drop (optEnd ds s)).drop g.length) = true := by rw [h1]; simpa [h4] using hd
    rw [option_top ds _ _ ⟨0, s, []⟩ (tail_nv ds _ (fun p => some p.caps) _ g.length _ _ (fun m => h (List.mem_of_mem_drop m))
      (fun j h0 hj => white_end s _ j hs (List.drop_suffix _ _) hj h0) hg hdg rfl rfl rfl)]
    simp [List.lookup, adv]
  | false =>
    obtain ⟨l, n⟩ := no_delim ds s hd
    have e : optEnd ds s = s.length := by unfold optEnd; rw [l, List.take_length, hs]
    rw [option_top ds _ [("option", s)] ⟨0, s, []⟩ ?_]
    · simp [List.lookup, hs]
    · unfold space
      rw [star_sat]
      simp only [adv, e, List.drop_length, List.takeWhile_nil, List.length_nil, downFrom, alt_m, seq_m, grp_m, eps_m, List.take_length]
      rw [delimRx_none ds _ _ (by simpa using n [] (List.nil_suffix)), Option.none_or, eol_m]
      simp
theorem opt_scan (ds : List PStr) (nv : Bool) (s : PStr) (h : 10 ∉ s) (hs : nv = true → rstrip s = s) : optMatch ds nv s = optScan ds nv s := by
  cases nv with
  | true => exact optNv_scan ds s h (hs rfl)
  | false =>
    cases hd : delimAt ds (s.drop (free ds s)) with
    | true => exact optRx_scan ds s h hd
    | false => rw [optRx_none ds s hd]; simp [optScan, hd]

/-! ### The law -/

/-- The text is the option, white space `g`, and `t`, where a delimiter begins: `vi`, the first of the list that does. The value is what follows it, without white
space in front. The option does not end in white space and no delimiter begins inside of it; none begins after more white space than `g`. -/
def IsOption (ds : List PStr) (s opt vi value : PStr) : Prop := ∃ g t, s = opt ++ g ++ t ∧ (∀ c ∈ g, isS c = true) ∧ delimAt ds t = true ∧ vi = firstDelim ds t ∧
  value = lstrip (t.drop vi.length) ∧ rstrip opt = opt ∧ (∀ i < opt.length, delimAt ds (s.drop i) = false) ∧
  ∀ g' t', s = opt ++ g' ++ t' → (∀ c ∈ g', isS c = true) → g.length < g'.length → delimAt ds t' = false
theorem free_le (ds : List PStr) (s : PStr) : ∀ i < free ds s, delimAt ds (s.drop i) = false := by
  intro i hi
  have := runLen_at (fun t => !delimAt ds t && t.length != 0) s i hi
  simp at this; exact this.1
theorem rstrip_idem (s : PStr) : rstrip (rstrip s) = rstrip s := by
  obtain ⟨w, h, hw⟩ := rstrip_split s
  by_cases e : rstrip s = []
  · rw [e]; rfl
  · unfold rstrip at *
    rw [List.reverse_reverse]
    have : ∀ l : PStr, (l.dropWhile isS).dropWhile isS = l.dropWhile isS := by
      intro l; induction l with
      | nil => rfl
      | cons c l ih => by_cases h : isS c <;> simp [h, ih]
    rw [this]
theorem app_drop (a b c : PStr) (i : Nat) (h : a.length + b.length = i) : (a ++ b ++ c).drop i = c := by subst h; rw [← List.length_append]; simp
theorem scan_option (ds : List PStr) (nv : Bool) (s opt vi value : PStr) (h : optScan ds nv s = some (opt, some vi, some value)) : IsOption ds s opt vi value := by
  unfold optScan at h
  cases hd : delimAt ds (s.drop (free ds s)) with
  | false => simp only [hd, Bool.false_eq_true, ite_false] at h; cases nv <;> simp at h
  | true =>
    simp only [hd, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨g, t, h1, h2, h3, h4⟩ := gap_white ds s
    have hg : g.length ≤ ((s.drop (optEnd ds s)).takeWhile isS).length := by rw [h1]; exact white_len g t h3
    have hdg : delimAt ds ((s.drop (optEnd ds s)).drop g.length) = true := by rw [h1]; simpa [h4] using hd
    obtain ⟨L1, L2, L3⟩ := lastGap_spec ds (s.drop (optEnd ds s)) _ _ hg hdg
    generalize lastGap ds (s.drop (optEnd ds s)) ((s.drop (optEnd ds s)).takeWhile isS).length = L at *
    have hf : free ds s ≤ s.length := runLen_le _ _
    have ho : (s.take (optEnd ds s)).length = optEnd ds s := by rw [List.length_take]; omega
    refine ⟨(s.drop (optEnd ds s)).take L, (s.drop (optEnd ds s)).drop L, ?_, ?_, L1, rfl, rfl, ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    · intro c hc
      have p := List.takeWhile_prefix isS (l := s.drop (optEnd ds s))
      have q : (s.drop (optEnd ds s)).take L = ((s.drop (optEnd ds s)).takeWhile isS).take L := by
        obtain ⟨w, hw⟩ := p
        conv => lhs; rw [← hw]
        rw [List.take_append_of_le_length L2]
      rw [q] at hc
      have := List.all_takeWhile (p := isS) (l := s.drop (optEnd ds s))
      rw [List.all_eq_true] at this
      exact this c (List.mem_of_mem_take hc)
    · have : s.take (optEnd ds s) = rstrip (s.take (free ds s)) := by
        rw [← rstrip_take (s.take (free ds s)), List.take_take, Nat.min_eq_left (by unfold optEnd at h2; omega)]; rfl
      rw [this, rstrip_idem]
    · intro i hi; exact free_le ds s i (by omega)
    · intro g' t' e w l
      have e2 : s.drop (optEnd ds s) = g' ++ t' := by
        have := app_drop (s.take (optEnd ds s)) [] (g' ++ t') (optEnd ds s) (by simpa using ho)
        rw [List.append_nil, ← List.append_assoc, ← e] at this; exact this
      have : g'.length ≤ ((s.drop (optEnd ds s)).takeWhile isS).length := by rw [e2]; exact white_len g' t' w
      have l' : L ≤ (s.drop (optEnd ds s)).length := Nat.le_trans L2 (List.takeWhile_prefix _).length_le
      rw [List.length_take, Nat.min_eq_left l'] at l
      have := L3 g'.length l this
      rw [e2] at this; simpa using this
theorem option_unique (ds : List PStr) (s o1 v1 a1 o2 v2 a2 : PStr) (h1 : IsOption ds s o1 v1 a1) (h2 : IsOption ds s o2 v2 a2) : (o1, v1, a1) = (o2, v2, a2) := by
  have half : ∀ o1 v1 a1 o2 v2 a2, IsOption ds s o1 v1 a1 → IsOption ds s o2 v2 a2 → o2.length ≤ o1.length := by
    rintro o1 v1 a1 o2 v2 a2 ⟨g1, t1, e1, w1, d1, _, _, _, _, _⟩ ⟨g2, t2, e2, w2, d2, _, _, r2, i2, _⟩
    refine Nat.le_of_not_lt fun lt => ?_
    have : o2.length ≤ o1.length + g1.length := by
      refine Nat.le_of_not_lt fun q => ?_
      have := i2 _ q
      rw [e1, app_drop _ _ _ _ rfl, d1] at this; cases this
    have p : o2 = o1 ++ g1.take (o2.length - o1.length) := by
      have q : s.take o2.length = o2 := take_len _ _ (g2 ++ t2) (by rw [e2, List.append_assoc])
      rw [← q]; conv => lhs; rw [e1]
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), List.take_append_of_le_length (by omega), q]
    have w : ∀ c ∈ g1.take (o2.length - o1.length), isS c = true := fun c hc => w1 c (List.mem_of_mem_take hc)
    have q : rstrip o2 = rstrip o1 := by
      rw [p]; generalize g1.take (o2.length - o1.length) = x at w
      unfold rstrip; rw [List.reverse_append, List.dropWhile_append, (dropWhile_nil _ _).2 (by simpa using w)]; simp
    have := congrArg List.length (r2.symm.trans q)
    have := rstrip_len o1
    omega
  have l := Nat.le_antisymm (half _ _ _ _ _ _ h2 h1) (half _ _ _ _ _ _ h1 h2)
  obtain ⟨g1, t1, e1, w1, d1, rfl, rfl, _, _, m1⟩ := h1
  obtain ⟨g2, t2, e2, w2, d2, rfl, rfl, _, _, m2⟩ := h2
  have eo : o1 = o2 := by
    have q1 := take_len s o1 (g1 ++ t1) (by rw [e1, List.append_assoc])
    have q2 := take_len s o2 (g2 ++ t2) (by rw [e2, List.append_assoc])
    rw [← q1, ← q2, l]
  subst eo
  have lg : g1.length = g2.length := by
    refine Nat.le_antisymm (Nat.le_of_not_lt fun q => ?_) (Nat.le_of_not_lt fun q => ?_)
    · have := m2 g1 t1 e1 w1 q; rw [d1] at this; cases this
    · have := m1 g2 t2 e2 w2 q; rw [d2] at this; cases this
  have et : t1 = t2 := by
    rw [← app_drop o1 g1 t1 _ rfl, ← app_drop o1 g2 t2 _ rfl, ← e1, ← e2, lg]
  subst et; rfl
/-- Every line without a newline inside; for `allow_no_value`, without white space at its end, which `clean` never has. -/
theorem opt_law (ds : List PStr) (nv : Bool) (s : PStr) (h : 10 ∉ s) (hs : nv = true → rstrip s = s) :
    (∀ opt vi value, optMatch ds nv s = some (opt, some vi, some value) ↔ IsOption ds s opt vi value) ∧
    ((∃ t, t <:+ s ∧ delimAt ds t = true) → ∃ opt vi value, optMatch ds nv s = some (opt, some vi, some value)) ∧
    ((∀ t, t <:+ s → delimAt ds t = false) → optMatch ds nv s = if nv then some (s, none, none) else none) := by
  rw [opt_scan ds nv s h hs]
  have ex : (∃ t, t <:+ s ∧ delimAt ds t = true) → ∃ opt vi value, optScan ds nv s = some (opt, some vi, some value) := by
    rintro ⟨t, h1, h2⟩
    cases hd : delimAt ds (s.drop (free ds s)) with
    | false => rw [(no_delim ds s hd).2 t h1] at h2; cases h2
    | true => unfold optScan; rw [if_pos hd]; exact ⟨_, _, _, rfl⟩
  refine ⟨fun opt vi value => ⟨scan_option ds nv s opt vi value, fun hi => ?_⟩, ex, fun hn => ?_⟩
  · obtain ⟨o, v, a, e⟩ := ex (by obtain ⟨g, t, e, _, d, _⟩ := hi; exact ⟨t, ⟨opt ++ g, e.symm⟩, d⟩)
    have := option_unique ds s _ _ _ _ _ _ hi (scan_option ds nv s o v a e)
    simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl, rfl⟩ := this; exact e
  · unfold optScan
    rw [if_neg (by rw [hn _ (List.drop_suffix _ _)]; simp)]
    cases nv with
    | true => simp [hs rfl]
    | false => rfl
end PyLean.CoreLibs.ConfigMod
