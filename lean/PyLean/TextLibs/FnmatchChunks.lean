import PyLean.TextLibs.FnmatchSpec

/-! The bracket with a `-` (`Lib/fnmatch.py:142-164`): the index-based chunk loop, the in-place
merge loop and `hyphenStuff` compute `chunkSplit`, `mergeR` and `hyphenSpec`. -/

namespace PyLean.TextLibs.Fnmatch

open PyLean

set_option linter.unusedSimpArgs false

/-! ### Index helpers -/

theorem drop_getD (l : S) (i : Nat) (h : i < l.length) : l.drop i = l.getD i 0 :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at h
  | cons x r ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i (by simp at h; omega)

theorem lslice_drop (s : S) (i a j : Nat) : lslice s (i + a) j = (lslice s i j).drop a := by
  unfold lslice
  rw [List.drop_take, List.drop_drop]
  congr 1
  omega

theorem lslice_take (s : S) (i a j : Nat) (h : a ≤ j - i) :
    lslice s i (i + a) = (lslice s i j).take a := by
  unfold lslice
  rw [List.take_take]
  congr 1
  omega

theorem lslice_length_le (s : S) (i j : Nat) : (lslice s i j).length ≤ j - i := by
  simp [lslice]
  omega

theorem lslice_head (s : S) (i j : Nat) (h1 : i < j) (h2 : j ≤ s.length) :
    (lslice s i j).head? = some (s.getD i 0) := by
  unfold lslice
  rw [drop_getD s i (by omega)]
  have : j - i = (j - i - 1) + 1 := by omega
  rw [this]
  simp

/-! ### The chunk loop -/

theorem chunkLoop_spec (pat : S) (j : Nat) (hj : j ≤ pat.length) :
    ∀ (f : Nat) (t : S) (i m : Nat) (chunks : List S), i ≤ j → t = lslice pat i j → t.length < f →
      ∃ i', chunkLoop pat j f i (i + m) chunks = .ok (i', chunks ++ (chunkSplit m t).1) ∧
        lslice pat i' j = (chunkSplit m t).2 := by
  intro f
  induction f with
  | zero => intro t i m chunks _ _ h; omega
  | succ f ih =>
    intro t i m chunks hij ht hf
    rw [chunkSplit]
    split
    · rename_i hn
      have hfind : strFind pat 45 (i + m) j = -1 := by
        unfold strFind
        rw [lslice_drop, ← ht, hn]
      refine ⟨i, ?_, ht.symm⟩
      simp only [chunkLoop, hfind]
      simp
    · rename_i d hd
      have hfind : strFind pat 45 (i + m) j = ((i + m + d : Nat) : Int) := by
        unfold strFind
        rw [lslice_drop, ← ht, hd]
      have hdl : d < t.length - m := by
        have := (firstIdx_some 45 _ d hd).1
        rwa [List.length_drop] at this
      have htl := lslice_length_le pat i j
      rw [← ht] at htl
      obtain ⟨i', h1, h2⟩ := ih (t.drop (m + d + 1)) (i + m + d + 1) 2
        (chunks ++ [lslice pat i (i + m + d)]) (by omega)
        (by rw [show i + m + d + 1 = i + (m + d + 1) by omega, lslice_drop, ← ht])
        (by simp only [List.length_drop]; omega)
      refine ⟨i', ?_, h2⟩
      simp only [chunkLoop, hfind]
      have hnn : ¬ (((i + m + d : Nat) : Int) < 0) := by omega
      simp only [hnn, if_false]
      have e1 : (((i + m + d : Nat) : Int)).toNat = i + m + d := by omega
      rw [e1, show i + m + d + 3 = i + m + d + 1 + 2 by omega, h1]
      rw [show i + m + d = i + (m + d) by omega, lslice_take pat i (m + d) j (by omega), ← ht]
      simp [Nat.add_assoc]

/-! ### Shape of the chunks -/

theorem chunkSplit_shape (m : Nat) (t : S) :
    ((chunkSplit m t).1 = [] → (chunkSplit m t).2 = t) ∧
    (∀ c, (chunkSplit m t).1.head? = some c → m ≤ c.length) ∧
    (∀ c ∈ (chunkSplit m t).1.tail, 2 ≤ c.length) := by
  rw [chunkSplit]
  split
  · simp
  · rename_i d hd
    have hdl : d < t.length - m := by
      have := (firstIdx_some 45 _ d hd).1
      rwa [List.length_drop] at this
    have ih := chunkSplit_shape 2 (t.drop (m + d + 1))
    refine ⟨by simp, ?_, ?_⟩
    · intro c hc
      simp only [List.head?_cons, Option.some.injEq] at hc
      subst hc
      simp; omega
    · intro c hc
      simp only [List.tail_cons] at hc
      cases h : (chunkSplit 2 (t.drop (m + d + 1))).1 with
      | nil => rw [h] at hc; simp at hc
      | cons c0 cs =>
        rw [h] at hc
        rw [h] at ih
        rcases List.mem_cons.mp hc with e | e
        · exact ih.2.1 c (by simp [e])
        · exact ih.2.2 c (by simpa using e)
termination_by t.length
decreasing_by
  all_goals simp only [List.length_drop]
  all_goals omega

/-! ### The merge loop -/

/-- Every chunk is non-empty, and every one but the last has at least two characters. -/
def MidOk : List S → Prop
  | [] => True
  | [d] => d ≠ []
  | d :: e :: r => 2 ≤ d.length ∧ MidOk (e :: r)

theorem MidOk_mem : ∀ (l : List S), MidOk l → ∀ x ∈ l, x ≠ []
  | [], _, x, hx => by simp at hx
  | [d], h, x, hx => by simp at hx; subst hx; exact h
  | d :: e :: r, h, x, hx => by
    rcases List.mem_cons.mp hx with e1 | e1
    · subst e1; intro c; rw [c] at h; simp [MidOk] at h
    · exact MidOk_mem (e :: r) h.2 x e1

theorem MidOk_drop : ∀ (l : List S) (k : Nat), MidOk l → MidOk (l.drop k)
  | [], k, _ => by simp [MidOk]
  | [d], k, h => by cases k <;> simp_all [MidOk]
  | d :: e :: r, k, h => by
    cases k with
    | zero => simpa using h
    | succ k => simpa using MidOk_drop (e :: r) k h.2

theorem MidOk_snoc : ∀ (l : List S) (x : S), (∀ y ∈ l, 2 ≤ y.length) → x ≠ [] → MidOk (l ++ [x])
  | [], x, _, hx => by simpa [MidOk] using hx
  | [d], x, h, hx => by simp [MidOk]; exact ⟨h d (by simp), hx⟩
  | d :: e :: r, x, h, hx => by
    simp only [List.cons_append]
    exact ⟨h d (by simp), by simpa using MidOk_snoc (e :: r) x (fun y hy => h y (by simp_all)) hx⟩

theorem mergeR_head : ∀ (d : S) (ds : List S), MidOk (d :: ds) →
    ∃ h t, mergeR (d :: ds) = h :: t ∧ h ≠ []
  | d, [], hm => ⟨d, [], by simp [mergeR, combine], hm⟩
  | d, e :: r, hm => by
    obtain ⟨h, t, he, hne⟩ := mergeR_head e r hm.2
    have hd : 2 ≤ d.length := hm.1
    simp only [mergeR] at he ⊢
    rw [he]
    by_cases hc : d.getLast?.getD 0 > h.head?.getD 0
    · refine ⟨d.dropLast ++ h.drop 1, t, by simp [combine, hc], ?_⟩
      intro c
      have := congrArg List.length c
      simp only [List.length_append, List.length_dropLast, List.length_nil] at this
      omega
    · exact ⟨d, h :: t, by simp [combine, hc], by intro c; rw [c] at hd; simp at hd⟩

theorem getD_mid (l r : List S) (x : S) : (l ++ x :: r).getD l.length [] = x := by
  induction l with
  | nil => simp
  | cons a l ih => simpa using ih

theorem getD_mid1 (l r : List S) (x y : S) : (l ++ x :: y :: r).getD (l.length + 1) [] = y := by
  induction l with
  | nil => simp
  | cons a l ih => simpa using ih

theorem set_mid (l r : List S) (x y : S) : (l ++ x :: r).set l.length y = l ++ y :: r := by
  induction l with
  | nil => simp
  | cons a l ih => simpa using ih

theorem erase_mid1 (l r : List S) (x y : S) : (l ++ x :: y :: r).eraseIdx (l.length + 1) = l ++ x :: r := by
  induction l with
  | nil => simp
  | cons a l ih => simpa using ih

theorem lastChar_ok (a : S) (h : a ≠ []) : lastChar a = .ok (a.getLast?.getD 0) := by
  unfold lastChar
  cases h' : a.getLast? with
  | none => simp at h'; exact absurd h' h
  | some c => rfl

theorem firstChar_ok (a : S) (h : a ≠ []) : firstChar a = .ok (a.head?.getD 0) := by
  unfold firstChar
  cases a with
  | nil => exact absurd rfl h
  | cons c r => rfl

theorem drop_getD' (L : List S) (j : Nat) (h : j < L.length) :
    L.drop j = L.getD j [] :: L.drop (j + 1) := by
  induction L generalizing j with
  | nil => simp at h
  | cons x r ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih j (by simp at h; omega)

theorem take_succ' (L : List S) (j : Nat) (h : j < L.length) :
    L.take (j + 1) = L.take j ++ [L.getD j []] := by
  induction L generalizing j with
  | nil => simp at h
  | cons x r ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih j (by simp at h; omega)

theorem mergeLoop_inv (L : List S) (c0 : S) (rest : List S) (hL : L = c0 :: rest) (h0 : c0 ≠ [])
    (hr : MidOk rest) :
    ∀ j, j < L.length → mergeLoop j (L.take j ++ mergeR (L.drop j)) = .ok (mergeR L) := by
  intro j
  induction j with
  | zero => intro _; simp [mergeLoop]
  | succ j ih =>
    intro hj
    have hdrop : L.drop (j + 1) = rest.drop j := by simp [hL]
    have hmid : MidOk (rest.drop j) := MidOk_drop rest j hr
    have hne : rest.drop j ≠ [] := by
      intro c
      have := congrArg List.length c
      simp [hL] at hj this
      omega
    obtain ⟨d, ds, hdd⟩ : ∃ d ds, rest.drop j = d :: ds := by
      cases h : rest.drop j with
      | nil => exact absurd h hne
      | cons d ds => exact ⟨d, ds, rfl⟩
    rw [hdd] at hmid
    obtain ⟨h, t, hm, hhne⟩ := mergeR_head d ds hmid
    have hjL : j < L.length := by omega
    have hdj := drop_getD' L j hjL
    have hane : L.getD j [] ≠ [] := by
      cases j with
      | zero => simpa [hL] using h0
      | succ j =>
        have hmem : L.getD (j + 1) [] ∈ rest := by
          have hj' : j < rest.length := by simp [hL] at hjL; omega
          simp only [hL, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          rw [List.getElem?_eq_getElem hj']
          simp
        exact MidOk_mem rest hr _ hmem
    have htake := take_succ' L j hjL
    have hlen : (L.take j).length = j := by simp; omega
    have hM : mergeR (L.drop (j + 1)) = h :: t := by rw [hdrop, hdd]; exact hm
    rw [hM, htake]
    simp only [List.append_assoc, List.singleton_append]
    have g1 : (L.take j ++ L.getD j [] :: h :: t).getD j [] = L.getD j [] := by
      have := getD_mid (L.take j) (h :: t) (L.getD j [])
      rwa [hlen] at this
    have g2 : (L.take j ++ L.getD j [] :: h :: t).getD (j + 1) [] = h := by
      have := getD_mid1 (L.take j) t (L.getD j []) h
      rwa [hlen] at this
    unfold mergeLoop
    simp only [g1, g2, lastChar_ok _ hane, firstChar_ok _ hhne, bind, Except.bind]
    have key : (if (L.getD j []).getLast?.getD 0 > h.head?.getD 0 then
        ((L.take j ++ L.getD j [] :: h :: t).set j ((L.getD j []).dropLast ++ h.drop 1)).eraseIdx (j + 1)
        else L.take j ++ L.getD j [] :: h :: t) =
        L.take j ++ mergeR (L.drop j) := by
      rw [hdj]
      simp only [mergeR]
      rw [hM]
      by_cases hc : (L.getD j []).getLast?.getD 0 > h.head?.getD 0
      · simp only [hc, if_true, combine]
        have s1 := set_mid (L.take j) (h :: t) (L.getD j []) ((L.getD j []).dropLast ++ h.drop 1)
        have s2 := erase_mid1 (L.take j) t ((L.getD j []).dropLast ++ h.drop 1) h
        rw [hlen] at s1 s2
        rw [s1, s2]
      · simp only [hc, if_false, combine]
    rw [key]
    exact ih (by omega)

theorem mergeLoop_spec (L : List S) (c0 : S) (rest : List S) (hL : L = c0 :: rest) (h0 : c0 ≠ [])
    (hr : MidOk rest) :
    mergeLoop (L.length - 1) L = .ok (mergeR L) := by
  have h := mergeLoop_inv L c0 rest hL h0 hr (L.length - 1) (by rw [hL]; simp)
  have hm : mergeR (L.drop (L.length - 1)) = L.drop (L.length - 1) := by
    have hlen : (L.drop (L.length - 1)).length = 1 := by rw [hL]; simp
    generalize L.drop (L.length - 1) = D at hlen ⊢
    match D, hlen with
    | [x], _ => simp [mergeR, combine]
  rw [hm, List.take_append_drop] at h
  exact h

theorem mem_dropLast' {α : Type} : ∀ (l : List α) (y : α), y ∈ l.dropLast → y ∈ l
  | [], y, h => by simp at h
  | [a], y, h => by simp at h
  | a :: b :: r, y, h => by
    rw [List.dropLast_cons_cons] at h
    rcases List.mem_cons.mp h with e | e
    · simp [e]
    · exact List.mem_cons_of_mem _ (mem_dropLast' (b :: r) y e)

/-! ### `hyphenStuff` -/

theorem fixLast_ok (m : Nat) (hm : 1 ≤ m) (t : S) (ht : t ≠ []) :
    ∃ c0 rest, fixLast (chunkSplit m t).1 (chunkSplit m t).2 = c0 :: rest ∧ c0 ≠ [] ∧ MidOk rest := by
  obtain ⟨h1, h2, h3⟩ := chunkSplit_shape m t
  generalize (chunkSplit m t).1 = cs at h1 h2 h3
  generalize (chunkSplit m t).2 = last at h1
  unfold fixLast
  by_cases hl : last = []
  · subst hl
    simp only [ne_eq, not_true_eq_false, if_false]
    cases cs with
    | nil => exact absurd (h1 rfl).symm ht
    | cons c cs' =>
      have hc : m ≤ c.length := h2 c rfl
      have h3' : ∀ y ∈ cs', 2 ≤ y.length := by simpa using h3
      cases cs' with
      | nil =>
        refine ⟨c ++ [45], [], by simp, by simp, trivial⟩
      | cons e r =>
        refine ⟨c, (e :: r).dropLast ++ [(e :: r).getLast?.getD [] ++ [45]], ?_, ?_, ?_⟩
        · simp [List.dropLast_cons_cons, List.getLast?_cons_cons]
        · intro e; rw [e] at hc; simp at hc; omega
        · apply MidOk_snoc
          · intro y hy; exact h3' y (mem_dropLast' _ _ hy)
          · simp
  · simp only [ne_eq, hl, not_false_eq_true, if_true]
    cases cs with
    | nil => exact ⟨last, [], by simp, hl, trivial⟩
    | cons c cs' =>
      have hc : m ≤ c.length := h2 c rfl
      refine ⟨c, cs' ++ [last], by simp, ?_, MidOk_snoc cs' last (by simpa using h3) hl⟩
      intro e; rw [e] at hc; simp at hc; omega

theorem hyphenStuff_spec (pat : S) (i j : Nat) (hij : i < j) (hj : j ≤ pat.length) :
    hyphenStuff pat i j = .ok (hyphenSpec (lslice pat i j)) := by
  obtain ⟨st, hst⟩ : ∃ st, st = lslice pat i j := ⟨_, rfl⟩
  have hhead := lslice_head pat i j hij hj
  rw [← hst] at hhead
  have hstne : st ≠ [] := by intro c; rw [c] at hhead; simp at hhead
  obtain ⟨m, hm⟩ : ∃ m, m = if st.head? = some 33 then 2 else 1 := ⟨_, rfl⟩
  have hk : (if pat.getD i 0 = 33 then i + 2 else i + 1) = i + m := by
    rw [hm, hhead]; split <;> simp_all
  have hsl := lslice_length_le pat i j
  obtain ⟨i', h1, h2⟩ := chunkLoop_spec pat j hj (pat.length + 1) st i m [] (by omega) hst
    (by rw [← hst] at hsl; omega)
  have hm1 : 1 ≤ m := by rw [hm]; split <;> omega
  obtain ⟨c0, rest, hf, hc0, hr⟩ := fixLast_ok m hm1 st hstne
  have hlc : lastChunk (chunkSplit m st).1 (chunkSplit m st).2 =
      .ok (fixLast (chunkSplit m st).1 (chunkSplit m st).2) := by
    unfold lastChunk fixLast
    by_cases hl : (chunkSplit m st).2 = []
    · simp only [hl, ne_eq, not_true_eq_false, if_false]
      cases h : (chunkSplit m st).1.getLast? with
      | none =>
        simp at h
        have := (chunkSplit_shape m st).1 h
        rw [hl] at this
        exact absurd this.symm hstne
      | some l => simp
    · simp [hl]
  have hspec : hyphenSpec st = ([45] : S).intercalate ((mergeR (c0 :: rest)).map escChunk) := by
    simp only [hyphenSpec]
    rw [← hm, hf]
  rw [← hst, hspec]
  unfold hyphenStuff
  simp only [hk, h1, h2, bind, Except.bind, pure, Except.pure, List.nil_append]
  rw [hlc, hf]
  simp only
  rw [mergeLoop_spec (c0 :: rest) c0 rest rfl hc0 hr]

end PyLean.TextLibs.Fnmatch
