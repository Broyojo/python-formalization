import PyLean.TextLibs.TextwrapFull

/-!
`_split` (`Lib/textwrap.py:157-177`): what the two tokenizers give for every text. The chunks spell the
text, each is all whitespace or has none, whitespace runs are whole, and:
* `wordsep_simple_re` (`break_on_hyphens` not `True`): whitespace and words alternate, so the chunks are
  exactly the maximal runs;
* `wordsep_re` (`break_on_hyphens is True`): a word is only cut next to a hyphen, and it is always cut
  after a hyphen with two letters on each side (`goof-ball` gives `goof-`, `ball`), the compound-word
  case the docstring describes.
-/

namespace PyLean.TextLibs.Textwrap

open PyLean

/-- Neighbouring items satisfy `R`. -/
def Adj {α : Type} (R : α → α → Prop) : List α → Prop
  | a :: b :: r => R a b ∧ Adj R (b :: r)
  | _ => True

/-- All characters are in `_whitespace`. -/
def allWs (x : List Nat) : Bool := x.all isTwWs

/-- No character is in `_whitespace`. -/
def noWs (x : List Nat) : Bool := x.all (fun c => !isTwWs c)

/-- The compound-word condition at a position: the two characters before the hyphen just passed (`bk`,
reversed, starts with it) are letters, and so are the next two (`r`). -/
def HB (bk r : List Nat) : Prop :=
  ∃ a b x y bk' r', bk = 45 :: b :: a :: bk' ∧ r = x :: y :: r' ∧
    isLt a = true ∧ isLt b = true ∧ isLt x = true ∧ isLt y = true

/-- At a chunk start: the chunk does not begin with a hyphen that the compound-word rule breaks after. -/
def Inv (back rest : List Nat) : Prop := ∀ r, rest = 45 :: r → ¬ HB (45 :: back) r

theorem isTwWs_cases (c : Nat) (h : isTwWs c = true) : c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 32 := by
  simp [isTwWs] at h; omega

theorem isLt_hyphen : isLt 45 = false := by decide

theorem isLt_ws (c : Nat) (h : isTwWs c = true) : isLt c = false := by
  rcases isTwWs_cases c h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem isTwWs_hyphen : isTwWs 45 = false := by decide

theorem hb_head {bk r : List Nat} (h : HB bk r) : bk.head? = some 45 := by
  obtain ⟨a, b, x, y, bk', r', rfl, -⟩ := h; rfl

theorem hb_hyph (back r : List Nat) (h : HB (45 :: back) r) : hyphBreak back r = true := by
  obtain ⟨a, b, x, y, bk', r', hb, rfl, ha, hb2, hx, hy⟩ := h
  simp only [List.cons.injEq, true_and] at hb
  subst hb
  have hy' : y ≠ 45 := by intro e; subst e; simp [isLt_hyphen] at hy
  unfold hyphBreak
  simp only [ha, hb2, Bool.and_self, Bool.true_or, Bool.true_and]
  split
  · rename_i heq; simp at heq; omega
  · rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨rfl, rfl, -⟩ := heq; simp [hx, hy]
  · rename_i h1 h2; exact absurd rfl (h2 x y r')

theorem dashesWord_cons {c : Nat} {r : List Nat} (h : dashesWord (c :: r) = true) :
    c = 45 ∧ ∃ r', r = 45 :: r' := by
  unfold dashesWord at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, -⟩ := h
  by_cases hc : c = 45
  · subst hc
    refine ⟨rfl, ?_⟩
    cases r with
    | nil => simp at h1
    | cons d r' =>
      by_cases hd : d = 45
      · exact ⟨r', by rw [hd]⟩
      · simp [List.takeWhile_cons, hd] at h1
  · simp [List.takeWhile_cons, hc] at h1

theorem dropWhile_head_not {p : Nat → Bool} {l r : List Nat} {d : Nat} (h : l.dropWhile p = d :: r) :
    p d = false := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp [List.dropWhile_cons, hx] at h; exact ih h
    · simp [List.dropWhile_cons, hx] at h; obtain ⟨rfl, -⟩ := h; simpa using hx

theorem all_takeWhile (p : Nat → Bool) (l : List Nat) : (l.takeWhile p).all p = true := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases hx : p x = true <;> simp_all [List.takeWhile_cons]

theorem split_one {m1 m2 : List Nat} {a : Nat} (h : [a] = m1 ++ m2) (h2 : m2 ≠ []) : m1 = [] := by
  cases m1 with
  | nil => rfl
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨-, h⟩ := h
    have := congrArg List.length h; simp at this
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h2

/-- One word: what `nws+?` takes, and where it stops. -/
theorem scan_spec (back acc rest : List Nat) (h0 : ¬ HB back rest) :
    ∃ m, (scanWord back acc rest).1 = acc ++ m ∧ rest = m ++ (scanWord back acc rest).2 ∧
      noWs m = true ∧
      (∀ m1 m2, m = m1 ++ m2 → m2 ≠ [] → ¬ HB (m1.reverse ++ back) (m2 ++ (scanWord back acc rest).2)) ∧
      ((scanWord back acc rest).2 = [] ∨ (∃ c r, (scanWord back acc rest).2 = c :: r ∧ isTwWs c = true) ∨
        (∃ r, (scanWord back acc rest).2 = 45 :: 45 :: r) ∨ m.getLast? = some 45) := by
  induction rest generalizing back acc with
  | nil =>
    refine ⟨[], by simp [scanWord], by simp [scanWord], rfl, ?_, by simp [scanWord]⟩
    intro m1 m2 h h2; simp at h; exact absurd h.2 h2
  | cons c r ih =>
    by_cases hA : (c == 45 && hyphBreak back r) = true
    · have hs : scanWord back acc (c :: r) = (acc ++ [45], r) := by simp [scanWord, hA]
      have hc : c = 45 := by simp at hA; exact hA.1
      subst hc
      rw [hs]
      refine ⟨[45], rfl, rfl, by decide, ?_, .inr (.inr (.inr rfl))⟩
      intro m1 m2 h h2
      obtain rfl := split_one h h2
      simp only [List.nil_append] at h
      rw [← h]; simpa using h0
    · by_cases hB : isTwWs c = true
      · have hs : scanWord back acc (c :: r) = (acc, c :: r) := by simp [scanWord, hA, hB]
        rw [hs]
        refine ⟨[], by simp, by simp, rfl, ?_, .inr (.inl ⟨c, r, rfl, hB⟩)⟩
        intro m1 m2 h h2; simp at h; exact absurd h.2 h2
      · by_cases hC : ((back.head?.map isWp == some true) && dashesWord (c :: r)) = true
        · have hs : scanWord back acc (c :: r) = (acc, c :: r) := by simp [scanWord, hA, hB, hC]
          rw [hs]
          simp only [Bool.and_eq_true] at hC
          obtain ⟨rfl, r', rfl⟩ := dashesWord_cons hC.2
          refine ⟨[], by simp, by simp, rfl, ?_, .inr (.inr (.inl ⟨r', rfl⟩))⟩
          intro m1 m2 h h2; simp at h; exact absurd h.2 h2
        · have hs : scanWord back acc (c :: r) = scanWord (c :: back) (acc ++ [c]) r := by
            simp [scanWord, hA, hB, hC]
          rw [hs]
          have h0' : ¬ HB (c :: back) r := by
            intro hh
            have hc : c = 45 := by have := hb_head hh; simpa using this
            subst hc
            exact hA (by simp [hb_hyph back r hh])
          obtain ⟨m, e1, e2, e3, e4, e5⟩ := ih (c :: back) (acc ++ [c]) h0'
          refine ⟨c :: m, by rw [e1]; simp, by simp only [List.cons_append]; exact congrArg _ e2, ?_, ?_, ?_⟩
          · simp only [noWs, List.all_cons, Bool.and_eq_true]
            exact ⟨by simpa using hB, e3⟩
          · intro m1 m2 h h2
            cases m1 with
            | nil =>
              simp only [List.nil_append] at h
              rw [← h]; simp only [List.reverse_nil, List.nil_append]
              have : c :: m ++ (scanWord (c :: back) (acc ++ [c]) r).2 = c :: r := by
                simp only [List.cons_append]; exact (congrArg _ e2).symm
              rw [this]; exact h0
            | cons x m1' =>
              simp only [List.cons_append, List.cons.injEq] at h
              obtain ⟨rfl, h⟩ := h
              have := e4 m1' m2 h h2
              simpa using this
          · rcases e5 with e5 | e5 | e5 | e5
            · exact .inl e5
            · exact .inr (.inl e5)
            · exact .inr (.inr (.inl e5))
            · refine .inr (.inr (.inr ?_))
              cases m with
              | nil => simp at e5
              | cons y ys => simpa [List.getLast?_cons] using e5

/-- The first chunk of `wordsep_re.split` and what it leaves. -/
theorem tokH_cons (back : List Nat) (c : Nat) (r : List Nat) (hi : Inv back (c :: r)) :
    ∃ t rest', tokH back (c :: r) = t :: tokH (t.reverse ++ back) rest' ∧ c :: r = t ++ rest' ∧ t ≠ [] ∧
      (allWs t = true ∨ noWs t = true) ∧ Inv (t.reverse ++ back) rest' ∧
      (∀ u t'', t = u ++ t'' → u ≠ [] → t'' ≠ [] → ¬ HB (u.reverse ++ back) (t'' ++ rest')) ∧
      (allWs t = true → ∀ d r', rest' = d :: r' → isTwWs d = false) ∧
      (noWs t = true → ∀ d r', rest' = d :: r' → isTwWs d = false → t.getLast? = some 45 ∨ d = 45) := by
  by_cases hw : isTwWs c = true
  · refine ⟨c :: r.takeWhile isTwWs, r.dropWhile isTwWs, by rw [tokH]; simp [hw], by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · left; simp only [allWs, List.all_cons, hw, Bool.true_and]; exact all_takeWhile _ _
    · intro r2 hr hh
      obtain ⟨a, b, x, y, bk', r', hb, -, -, hb2, -, -⟩ := hh
      have hall : allWs (c :: r.takeWhile isTwWs) = true := by
        simp only [allWs, List.all_cons, hw, Bool.true_and]; exact all_takeWhile _ _
      simp only [List.cons.injEq, true_and] at hb
      have : b ∈ (c :: r.takeWhile isTwWs) := by
        have : b ∈ (c :: r.takeWhile isTwWs).reverse ++ back := by rw [hb]; simp
        simp only [List.mem_append, List.mem_reverse] at this
        rcases this with h | h
        · exact h
        · have hne : (c :: r.takeWhile isTwWs).reverse ≠ [] := by simp
          obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hne
          rw [hz] at hb; simp at hb
          have : z ∈ (c :: r.takeWhile isTwWs).reverse := by rw [hz]; simp
          rw [hb.1] at this; simp only [List.mem_reverse] at this; exact this
      simp only [allWs, List.all_eq_true] at hall
      rw [isLt_ws b (hall b this)] at hb2; simp at hb2
    · intro u t'' h hu ht hh
      have hall : allWs (c :: r.takeWhile isTwWs) = true := by
        simp only [allWs, List.all_cons, hw, Bool.true_and]; exact all_takeWhile _ _
      have h1 := hb_head hh
      obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hu)
      rw [hz] at h1; simp at h1; subst h1
      have : (45 : Nat) ∈ c :: r.takeWhile isTwWs := by
        rw [h]; simp only [List.mem_append]; left
        rw [← List.mem_reverse, hz]; simp
      simp only [allWs, List.all_eq_true] at hall
      have := hall _ this; simp [isTwWs] at this
    · intro _ d r' hd; exact dropWhile_head_not hd
    · intro hn; simp [noWs, hw] at hn
  · by_cases he : ((back.head?.map isWp == some true) && dashesWord (c :: r)) = true
    · have hd := dashesWord_cons (by simp only [Bool.and_eq_true] at he; exact he.2)
      obtain ⟨rfl, -⟩ := hd
      have hall : (45 :: r.takeWhile (· == 45)).all (· == 45) = true := by
        simp only [List.all_cons, beq_self_eq_true, Bool.true_and]; exact all_takeWhile _ _
      have mem45 : ∀ z ∈ (45 :: r.takeWhile (· == 45)), z = 45 := by
        intro z hz; simp only [List.all_eq_true] at hall; simpa using hall z hz
      refine ⟨45 :: r.takeWhile (· == 45), r.dropWhile (· == 45), by rw [tokH]; simp [hw, he], by simp, by simp,
        ?_, ?_, ?_, ?_, ?_⟩
      · right; simp only [noWs, List.all_eq_true]; intro z hz; rw [mem45 z hz]; decide
      · intro r2 hr; have := dropWhile_head_not hr; simp at this
      · intro u t'' h hu ht hh
        obtain ⟨a, b, x, y, bk', r', -, hr, -, -, hx, -⟩ := hh
        obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil ht
        have : x = z := by rw [hz] at hr; simp at hr; exact hr.1.symm
        have hz45 : z = 45 := mem45 z (by rw [h, hz]; simp)
        rw [this, hz45, isLt_hyphen] at hx; simp at hx
      · intro ha; simp [allWs, isTwWs] at ha
      · intro _ d r' _ _
        left
        rw [List.getLast?_eq_some_getLast (by simp)]
        simp only [Option.some.injEq]
        exact mem45 _ (List.getLast_mem _)
    · have hsc : ¬ HB (c :: back) r := by
        intro hh
        have hc : c = 45 := by have := hb_head hh; simpa using this
        subst hc; exact hi r rfl hh
      obtain ⟨m, e1, e2, e3, e4, e5⟩ := scan_spec (c :: back) [c] r hsc
      refine ⟨(scanWord (c :: back) [c] r).1, (scanWord (c :: back) [c] r).2, by rw [tokH]; simp [hw, he],
        by rw [e1]; simp only [List.singleton_append, List.cons_append]; exact congrArg _ e2,
        by rw [e1]; simp, ?_, ?_, ?_, ?_, ?_⟩
      · right; rw [e1]; simp only [noWs, List.singleton_append, List.all_cons, Bool.and_eq_true]
        exact ⟨by simpa using hw, e3⟩
      · intro r2 hr hh
        obtain ⟨a, b, x, y, bk', r', hb, hr', -, hb2, hx, -⟩ := hh
        rw [hr] at e5
        rcases e5 with e5 | ⟨d, _, e5, hd⟩ | ⟨r3, e5⟩ | e5
        · simp at e5
        · simp at e5; rw [← e5.1] at hd; simp [isTwWs] at hd
        · simp at e5; rw [e5] at hr'; simp at hr'; rw [← hr'.1, isLt_hyphen] at hx; simp at hx
        · rw [e1] at hb
          simp only [List.cons.injEq, true_and] at hb
          rcases List.eq_nil_or_concat m with hm | ⟨L, z, hm⟩
          · subst hm; simp at e5
          subst hm
          simp at e5; subst e5
          have : ([c] ++ (L ++ [45])).reverse = 45 :: (L.reverse ++ [c]) := by simp
          simp only [List.concat_eq_append, this] at hb; simp at hb; rw [← hb.1, isLt_hyphen] at hb2; simp at hb2
      · intro u t'' h hu ht hh
        rw [e1] at h
        cases u with
        | nil => exact hu rfl
        | cons x u' =>
          simp only [List.singleton_append, List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          have := e4 u' t'' h ht
          apply this
          simpa using hh
      · intro ha d r' hd
        have hc : isTwWs c = true := by rw [e1] at ha; simp [allWs] at ha; exact ha.1
        exact absurd hc hw
      · intro _ d r' hd hdw
        rw [hd] at e5
        rcases e5 with e5 | ⟨d', _, e5, hd'⟩ | ⟨r3, e5⟩ | e5
        · simp at e5
        · simp at e5; rw [e5.1] at hdw; rw [hdw] at hd'; simp at hd'
        · simp at e5; exact .inr e5.1
        · left; rw [e1]
          cases m with
          | nil => simp at e5
          | cons y ys => simpa [List.getLast?_cons] using e5

theorem inv_nil (rest : List Nat) : Inv [] rest := by
  intro r _ hh
  obtain ⟨a, b, x, y, bk', r', hb, -⟩ := hh
  simp at hb

/-- Everything about the chunks of `wordsep_re`, from any position. -/
theorem tokH_props : ∀ n (back rest : List Nat), rest.length ≤ n → Inv back rest →
    (tokH back rest).flatten = rest ∧
    (∀ x ∈ tokH back rest, x ≠ [] ∧ (allWs x = true ∨ noWs x = true)) ∧
    Adj (fun a b => ¬ (allWs a = true ∧ allWs b = true)) (tokH back rest) ∧
    Adj (fun a b => noWs a = true → noWs b = true → a.getLast? = some 45 ∨ b.head? = some 45) (tokH back rest) ∧
    (∀ u v, rest = u ++ v → u ≠ [] → HB (u.reverse ++ back) v → ∃ k, ((tokH back rest).take k).flatten = u) ∧
    (∀ d r', rest = d :: r' → ∃ t ts, tokH back rest = t :: ts ∧ t.head? = some d) := by
  intro n
  induction n with
  | zero =>
    intro back rest hl _
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    refine ⟨by simp [tokH], by simp [tokH], by simp [tokH, Adj], by simp [tokH, Adj], ?_, by simp⟩
    intro u v h hu; simp at h; exact absurd h.1 hu
  | succ n ih =>
    intro back rest hl hi
    cases rest with
    | nil =>
      refine ⟨by simp [tokH], by simp [tokH], by simp [tokH, Adj], by simp [tokH, Adj], ?_, by simp⟩
      intro u v h hu; simp at h; exact absurd h.1 hu
    | cons c r =>
      obtain ⟨t, rest', e, ec, tne, tcls, tinv, tinner, tmaxws, tnext⟩ := tokH_cons back c r hi
      have hlen : rest'.length ≤ n := by
        have h1 := congrArg List.length ec
        have h2 := List.length_pos_iff.mpr tne
        simp only [List.length_cons, List.length_append] at h1 hl
        omega
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ih (t.reverse ++ back) rest' hlen tinv
      rw [e]
      have hhead : t.head? = some c := by
        cases t with
        | nil => exact absurd rfl tne
        | cons y ys => simp at ec; simp [ec.1]
      refine ⟨by simp [p1, ec], ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨tne, tcls⟩
        · exact p2 x hx
      · cases rest' with
        | nil => simp [tokH, Adj]
        | cons d r' =>
          obtain ⟨t', ts, e', h'⟩ := p6 d r' rfl
          rw [e'] at p3 ⊢
          refine ⟨?_, p3⟩
          rintro ⟨ha, hb⟩
          have hdw := tmaxws ha d r' rfl
          cases t' with
          | nil => simp at h'
          | cons z zs =>
            simp at h'; subst h'
            simp [allWs] at hb; rw [hb.1] at hdw; simp at hdw
      · cases rest' with
        | nil => simp [tokH, Adj]
        | cons d r' =>
          obtain ⟨t', ts, e', h'⟩ := p6 d r' rfl
          rw [e'] at p4 ⊢
          refine ⟨?_, p4⟩
          intro ha hb
          cases t' with
          | nil => simp at h'
          | cons z zs =>
            simp at h'; subst h'
            have hdw : isTwWs z = false := by simp [noWs] at hb; simpa using hb.1
            rcases tnext ha z r' rfl hdw with h1 | h1
            · exact .inl h1
            · exact .inr (by simp [h1])
      · intro u v h hu hb
        rw [ec] at h
        rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
        · by_cases ha : a' = []
          · subst ha; simp at h1; subst h1; exact ⟨1, by simp⟩
          · obtain ⟨k, hk⟩ := p5 a' v h2 ha (by rw [h1] at hb; simpa using hb)
            exact ⟨k + 1, by simp [hk, h1]⟩
        · by_cases hc : c' = []
          · subst hc; simp at h1; subst h1; exact ⟨1, by simp⟩
          · exact absurd (by rw [← h2]; exact hb) (tinner u c' h1 hu hc)
      · intro d r' h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨t, _, rfl, hhead⟩

/-- Everything about the chunks of `wordsep_simple_re`. -/
theorem tokS_props : ∀ n (rest : List Nat), rest.length ≤ n →
    (tokS rest).flatten = rest ∧
    (∀ x ∈ tokS rest, x ≠ [] ∧ (allWs x = true ∨ noWs x = true)) ∧
    Adj (fun a b => allWs a ≠ allWs b) (tokS rest) ∧
    (∀ d r', rest = d :: r' → ∃ t ts, tokS rest = t :: ts ∧ t.head? = some d) := by
  intro n
  induction n with
  | zero =>
    intro rest hl
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨by simp [tokS], by simp [tokS], by simp [tokS, Adj], by simp⟩
  | succ n ih =>
    intro rest hl
    cases rest with
    | nil => exact ⟨by simp [tokS], by simp [tokS], by simp [tokS, Adj], by simp⟩
    | cons c r =>
      by_cases hw : isTwWs c = true
      · have e : tokS (c :: r) = (c :: r.takeWhile isTwWs) :: tokS (r.dropWhile isTwWs) := by
          rw [tokS]; simp [hw]
        have hlen : (r.dropWhile isTwWs).length ≤ n := by
          have := StrSearch.dropWhile_length_le isTwWs r; simp at hl; omega
        obtain ⟨p1, p2, p3, p4⟩ := ih _ hlen
        rw [e]
        have hall : allWs (c :: r.takeWhile isTwWs) = true := by
          simp only [allWs, List.all_cons, hw, Bool.true_and]; exact all_takeWhile _ _
        refine ⟨by simp [p1], ?_, ?_, ?_⟩
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨by simp, .inl hall⟩
          · exact p2 x hx
        · cases hd : r.dropWhile isTwWs with
          | nil => simp [tokS, Adj]
          | cons d r' =>
            obtain ⟨t', ts, e', h'⟩ := p4 d r' hd
            rw [hd] at p3 e'; rw [e'] at p3 ⊢
            refine ⟨?_, p3⟩
            have hdw := dropWhile_head_not hd
            cases t' with
            | nil => simp at h'
            | cons z zs => simp at h'; subst h'; show allWs _ ≠ allWs _; rw [hall]; simp [allWs, hdw]
        · intro d r' h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, _, rfl, rfl⟩
      · have e : tokS (c :: r) = (c :: r.takeWhile (fun x => !isTwWs x)) :: tokS (r.dropWhile (fun x => !isTwWs x)) := by
          rw [tokS]; simp [hw]
        have hlen : (r.dropWhile (fun x => !isTwWs x)).length ≤ n := by
          have := StrSearch.dropWhile_length_le (fun x => !isTwWs x) r; simp at hl; omega
        obtain ⟨p1, p2, p3, p4⟩ := ih _ hlen
        rw [e]
        have hall : noWs (c :: r.takeWhile (fun x => !isTwWs x)) = true := by
          simp only [noWs, List.all_cons, Bool.and_eq_true]; exact ⟨by simpa using hw, all_takeWhile _ _⟩
        have hallf : allWs (c :: r.takeWhile (fun x => !isTwWs x)) = false := by
          simp only [allWs, List.all_cons]; simp [show isTwWs c = false by simpa using hw]
        refine ⟨by simp [p1], ?_, ?_, ?_⟩
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨by simp, .inr hall⟩
          · exact p2 x hx
        · cases hd : r.dropWhile (fun x => !isTwWs x) with
          | nil => simp [tokS, Adj]
          | cons d r' =>
            obtain ⟨t', ts, e', h'⟩ := p4 d r' hd
            rw [hd] at p3 e'; rw [e'] at p3 ⊢
            refine ⟨?_, p3⟩
            have hdw := dropWhile_head_not hd
            cases t' with
            | nil => simp at h'
            | cons z zs =>
              simp at h'; subst h'
              have hz : isTwWs z = true := by simpa using hdw
              obtain ⟨-, h2⟩ := p2 (z :: zs) (by rw [hd, e']; simp)
              show allWs _ ≠ allWs _
              rcases h2 with h2 | h2
              · rw [hallf, h2]; simp
              · simp [noWs, hz] at h2
        · intro d r' h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, _, rfl, rfl⟩

theorem adj_mono {α : Type} {R S : α → α → Prop} (h : ∀ a b, R a b → S a b) : ∀ l : List α, Adj R l → Adj S l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: r, ⟨h1, h2⟩ => ⟨h a b h1, adj_mono h (b :: r) h2⟩

theorem filter_nonempty (l : List (List Nat)) (h : ∀ x ∈ l, x ≠ []) : l.filter (fun x => !x.isEmpty) = l := by
  rw [List.filter_eq_self]; intro x hx; simpa using h x hx

/-- `_split`, `Lib/textwrap.py:157-177`, for every text and both regexes. The mode is chosen by
`break_on_hyphens is True`, not by its truth value. -/
def SplitChunks : Prop :=
  ∀ (c : Cfg) (text : List Nat),
    (split c text).flatten = text ∧
    (∀ x ∈ split c text, x ≠ [] ∧ (allWs x = true ∨ noWs x = true)) ∧
    Adj (fun a b => ¬ (allWs a = true ∧ allWs b = true)) (split c text) ∧
    (c.bohIsTrue = false → Adj (fun a b => allWs a ≠ allWs b) (split c text)) ∧
    (c.bohIsTrue = true →
      Adj (fun a b => noWs a = true → noWs b = true → a.getLast? = some 45 ∨ b.head? = some 45) (split c text) ∧
      ∀ u a b x y v, text = u ++ [a, b, 45, x, y] ++ v → isLt a = true → isLt b = true → isLt x = true →
        isLt y = true → ∃ k, ((split c text).take k).flatten = u ++ [a, b, 45])

theorem splitChunks_proven : SplitChunks := by
  intro c text
  by_cases hb : c.bohIsTrue = true
  · have hs : split c text = tokH [] text := by
      obtain ⟨-, p2, -⟩ := tokH_props text.length [] text (Nat.le_refl _) (inv_nil text)
      simp only [split, hb, ite_true]
      exact filter_nonempty _ (fun x hx => (p2 x hx).1)
    obtain ⟨p1, p2, p3, p4, p5, -⟩ := tokH_props text.length [] text (Nat.le_refl _) (inv_nil text)
    rw [hs]
    refine ⟨p1, p2, p3, fun h => by rw [hb] at h; simp at h, fun _ => ⟨p4, ?_⟩⟩
    intro u a b x y v ht ha hb2 hx hy
    apply p5 (u ++ [a, b, 45]) ([x, y] ++ v) (by rw [ht]; simp) (by simp)
    exact ⟨a, b, x, y, u.reverse, v, by simp, by simp, ha, hb2, hx, hy⟩
  · have hb' : c.bohIsTrue = false := by simpa using hb
    obtain ⟨p1, p2, p3, -⟩ := tokS_props text.length text (Nat.le_refl _)
    have hs : split c text = tokS text := by
      simp only [split, hb', Bool.false_eq_true, ite_false]
      exact filter_nonempty _ (fun x hx => (p2 x hx).1)
    rw [hs]
    refine ⟨p1, p2, adj_mono (fun a b h hh => h (by rw [hh.1, hh.2])) _ p3, fun _ => p3,
      fun h => by rw [hb'] at h; simp at h⟩

/-- The doc example of `_split`, `Lib/textwrap.py:163-170`, both ways. -/
example : split {} ("Look, goof-ball -- use the -b option!".toList.map Char.toNat) =
    ["Look,", " ", "goof-", "ball", " ", "--", " ", "use", " ", "the", " ", "-b", " ", "option!"].map
      (fun s => s.toList.map Char.toNat) := by decide +kernel

example : split { bohIsTrue := false } ("Look, goof-ball -- use the -b option!".toList.map Char.toNat) =
    ["Look,", " ", "goof-ball", " ", "--", " ", "use", " ", "the", " ", "-b", " ", "option!"].map
      (fun s => s.toList.map Char.toNat) := by decide +kernel

end PyLean.TextLibs.Textwrap
