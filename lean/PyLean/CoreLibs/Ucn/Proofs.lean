import PyLean.CoreLibs.Ucn.Laws

/-! The model obeys the laws. -/

namespace PyLean.CoreLibs.Ucn
variable (T : Table)

theorem getD_mid (a b : List Nat) (x d : Nat) (i : Nat) (h : i = a.length) : (a ++ x :: b).getD i d = x := by subst h; simp [List.getD_eq_getElem?_getD]
theorem set_mid (a b : List Nat) (x y : Nat) (i : Nat) (h : i = a.length) : (a ++ x :: b).set i y = a ++ y :: b := by subst h; simp
/-- The greater ones, hi, go one place up, and the hole x comes before them. -/
theorem shift_law (c : Nat) (a lo hi q : List Nat) (x : Nat) (h1 : ∀ y ∈ lo, byte (T.combining y) ≤ c) (h2 : ∀ y ∈ hi, c < byte (T.combining y)) :
    ∃ z, shift T c a.length (lo.length + hi.length) (a ++ lo ++ hi ++ x :: q) = (a.length + lo.length, a ++ lo ++ z :: hi ++ q) ∧ (hi = [] → z = x) := by
  generalize n : hi.length = m
  induction m generalizing hi x q with
  | zero =>
    have : hi = [] := List.length_eq_zero_iff.1 n
    subst this
    refine ⟨x, ?_, fun _ => rfl⟩
    rcases List.eq_nil_or_concat lo with e | ⟨l, y, e⟩
    · subst e; simp [shift]
    · rw [List.concat_eq_append] at e
      subst e
      have g : (a ++ (l ++ [y]) ++ [] ++ x :: q).getD (a.length + l.length) 0 = y := by
        rw [show a ++ (l ++ [y]) ++ [] ++ x :: q = (a ++ l) ++ y :: (x :: q) by simp]; exact getD_mid _ _ _ _ _ (by simp)
      have k := h1 y (by simp)
      have e : (l ++ [y]).length + 0 = l.length + 1 := by simp
      rw [e, shift, g]
      simp only [k, if_true]
      simp [Nat.add_assoc]
  | succ m ih =>
    rcases List.eq_nil_or_concat hi with e | ⟨l, y, e⟩
    · subst e; simp at n
    · rw [List.concat_eq_append] at e
      subst e
      have ln : l.length = m := by simpa using n
      have g : (a ++ lo ++ (l ++ [y]) ++ x :: q).getD (a.length + (lo.length + m)) 0 = y := by
        rw [show a ++ lo ++ (l ++ [y]) ++ x :: q = (a ++ lo ++ l) ++ y :: (x :: q) by simp]; exact getD_mid _ _ _ _ _ (by simp; omega)
      have s : (a ++ lo ++ (l ++ [y]) ++ x :: q).set (a.length + (lo.length + m) + 1) y = a ++ lo ++ l ++ y :: (y :: q) := by
        rw [show a ++ lo ++ (l ++ [y]) ++ x :: q = (a ++ lo ++ (l ++ [y])) ++ x :: q by simp, set_mid _ _ _ _ _ (by simp; omega)]; simp
      have k := h2 y (by simp)
      obtain ⟨z, e, _⟩ := ih l (y :: q) y (fun v hv => h2 v (by simp [hv])) ln
      refine ⟨z, ?_, by simp⟩
      rw [show lo.length + (m + 1) = (lo.length + m) + 1 by omega, shift, g]
      simp only [show ¬ byte (T.combining y) ≤ c by omega, if_false]
      rw [s, e]; simp
theorem flat_congr {l : List Nat} {f g : Nat → List Nat} (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih fun x hx => h x (by simp [hx])]
theorem flat_nil (l : List Nat) : l.flatMap (fun _ => ([] : List Nat)) = [] := by induction l <;> simp_all
theorem split_ordered (l : List Nat) (c : Nat) (h : c < 256) : ordered T l = ((List.range' 0 (c + 1)).flatMap fun c => l.filter fun x => byte (T.combining x) = c) ++ (List.range' (c + 1) (255 - c)).flatMap fun c => l.filter fun x => byte (T.combining x) = c := by
  unfold ordered
  rw [← List.flatMap_append, List.range_eq_range']
  congr 1
  have := List.range'_append_1 (s := 0) (m := c + 1) (n := 255 - c)
  rw [show 0 + (c + 1) = c + 1 by omega] at this
  rw [this]; congr 1; omega
theorem low_one (l : List Nat) (x : Nat) : (List.range' 0 (byte (T.combining x) + 1)).flatMap (fun c => (l ++ [x]).filter fun y => byte (T.combining y) = c) = (List.range' 0 (byte (T.combining x) + 1)).flatMap (fun c => l.filter fun y => byte (T.combining y) = c) ++ [x] := by
  rw [List.range'_1_concat]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append, Nat.zero_add]
  have e : (List.range' 0 (byte (T.combining x))).flatMap (fun c => l.filter (fun y => decide (byte (T.combining y) = c)) ++ [x].filter fun y => decide (byte (T.combining y) = c)) = (List.range' 0 (byte (T.combining x))).flatMap fun c => l.filter fun y => decide (byte (T.combining y) = c) := by
    apply flat_congr
    intro c hc
    rw [List.mem_range'_1] at hc
    have : ¬ byte (T.combining x) = c := by omega
    simp [this]
  rw [e]; simp
theorem high_one (l : List Nat) (x : Nat) : (List.range' (byte (T.combining x) + 1) (255 - byte (T.combining x))).flatMap (fun c => (l ++ [x]).filter fun y => byte (T.combining y) = c) = (List.range' (byte (T.combining x) + 1) (255 - byte (T.combining x))).flatMap fun c => l.filter fun y => byte (T.combining y) = c := by
  apply flat_congr
  intro c hc
  rw [List.mem_range'_1] at hc
  have : ¬ byte (T.combining x) = c := by omega
  simp [this]
theorem ordered_length (l : List Nat) : (ordered T l).length = l.length := by
  suffices h : ∀ r : List Nat, (ordered T r.reverse).length = r.length by simpa using h l.reverse
  intro r
  induction r with
  | nil => simp only [ordered, List.reverse_nil, List.filter_nil, flat_nil, List.length_nil]
  | cons x r ih =>
    rw [List.reverse_cons]
    generalize r.reverse = l at ih
    have b : byte (T.combining x) < 256 := Nat.mod_lt _ (by decide)
    rw [split_ordered T _ _ b, low_one, high_one]
    rw [split_ordered T _ _ b] at ih
    simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega
theorem place_law (a l b : List Nat) (x : Nat) : place T a.length (a ++ ordered T l ++ x :: b) (a.length + l.length) = a ++ ordered T (l ++ [x]) ++ b := by
  have c : byte (T.combining x) < 256 := Nat.mod_lt _ (by decide)
  have n := ordered_length T l
  unfold place
  rw [getD_mid (a ++ ordered T l) b x 0 _ (by simp [n])]
  rw [split_ordered T (l ++ [x]) _ c, low_one, high_one]
  rw [split_ordered T l _ c] at n ⊢
  have h1 : ∀ y ∈ (List.range' 0 (byte (T.combining x) + 1)).flatMap (fun c => l.filter fun y => byte (T.combining y) = c), byte (T.combining y) ≤ byte (T.combining x) := by
    intro y hy; simp only [List.mem_flatMap, List.mem_range'_1, List.mem_filter, decide_eq_true_eq] at hy; omega
  have h2 : ∀ y ∈ (List.range' (byte (T.combining x) + 1) (255 - byte (T.combining x))).flatMap (fun c => l.filter fun y => byte (T.combining y) = c), byte (T.combining x) < byte (T.combining y) := by
    intro y hy; simp only [List.mem_flatMap, List.mem_range'_1, List.mem_filter, decide_eq_true_eq] at hy; omega
  generalize (List.range' 0 (byte (T.combining x) + 1)).flatMap (fun c => l.filter fun y => byte (T.combining y) = c) = lo at *
  generalize (List.range' (byte (T.combining x) + 1) (255 - byte (T.combining x))).flatMap (fun c => l.filter fun y => byte (T.combining y) = c) = hi at *
  rw [List.length_append] at n
  obtain ⟨z, e, hz⟩ := shift_law T (byte (T.combining x)) a lo hi b x h1 h2
  dsimp only
  rw [show a.length + l.length - a.length = lo.length + hi.length by omega, show a ++ (lo ++ hi) ++ x :: b = a ++ lo ++ hi ++ x :: b by simp, e]
  dsimp only
  by_cases q : hi = []
  · have zx := hz q
    subst q; subst zx
    rw [if_neg (by simp at n ⊢; omega)]; simp
  · have : 0 < hi.length := List.length_pos_iff.2 q
    rw [if_pos (by omega), show a ++ lo ++ z :: hi ++ b = (a ++ lo) ++ z :: (hi ++ b) by simp, set_mid _ _ _ _ _ (by simp)]; simp
theorem fold_law (a r l b : List Nat) : (List.range' (a.length + l.length) r.length).foldl (place T a.length) (a ++ ordered T l ++ (r ++ b)) = a ++ ordered T (l ++ r) ++ b := by
  induction r generalizing l with
  | nil => simp
  | cons x r ih =>
    rw [List.length_cons, List.range'_succ, List.foldl_cons, List.cons_append, place_law]
    have := ih (l ++ [x])
    rw [show a.length + (l ++ [x]).length = a.length + l.length + 1 by simp; omega] at this
    rw [this]; simp
theorem insertion_law (a run b : List Nat) : insertion T (a ++ run ++ b) a.length (a.length + run.length) = a ++ ordered T run ++ b := by
  unfold insertion
  cases run with
  | nil => simp [ordered]
  | cons x r =>
    have o : ordered T [x] = [x] := by
      have c : byte (T.combining x) < 256 := Nat.mod_lt _ (by decide)
      have l := low_one T [] x
      have h := high_one T [] x
      rw [List.nil_append] at l h
      rw [split_ordered T _ _ c, l, h]; simp [flat_nil]
    have f := fold_law T a r [x] b
    rw [o] at f
    rw [show a.length + (x :: r).length - (a.length + 1) = r.length by simp; omega]
    simpa using f

theorem find_law (l : List Reindex) (code : Nat) (h : InOrder l) : (∀ r ∈ l, r.start ≤ code → code ≤ r.start + r.count → findIndex (l ++ [⟨0, 0, 0⟩]) code = ((r.index + (code - r.start) : Nat) : Int)) ∧
    ((∀ r ∈ l, ¬ (r.start ≤ code ∧ code ≤ r.start + r.count)) → findIndex (l ++ [⟨0, 0, 0⟩]) code = -1) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h
    rw [List.pairwise_cons] at h2
    have ih := ih ⟨fun r hr => h1 r (by simp [hr]), h2.2⟩
    have a0 : ¬ a.start = 0 := by have := h1 a (by simp); omega
    have u : findIndex (a :: l ++ [⟨0, 0, 0⟩]) code = if code < a.start then -1 else if code ≤ a.start + a.count then ((a.index + (code - a.start) : Nat) : Int) else findIndex (l ++ [⟨0, 0, 0⟩]) code := by
      rw [List.cons_append, findIndex, if_neg a0]
    rw [u]
    refine ⟨?_, ?_⟩
    · intro r hr r1 r2
      rw [List.mem_cons] at hr
      rcases hr with e | hr
      · subst e; rw [if_neg (by omega), if_pos r2]
      · have := h2.1 r hr
        rw [if_neg (by omega), if_neg (by omega)]; exact ih.1 r hr r1 r2
    · intro no
      have := no a (by simp)
      by_cases c : code < a.start
      · rw [if_pos c]
      · rw [if_neg c, if_neg (by omega)]; exact ih.2 fun r hr => no r (by simp [hr])

def bits (nfc k : Bool) : Nat := (if nfc then 4 else 0) + (if k then 2 else 0)
theorem bits_answer (nfc k : Bool) (c : Nat) : (byte (T.quick c) >>> bits nfc k) &&& 3 = answer T nfc k c := by
  rw [show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  unfold byte answer bits
  cases nfc <;> cases k <;> simp <;> omega
theorem bits_mask (nfc k : Bool) (c : Nat) : byte (T.quick c) &&& (3 <<< bits nfc k) ≠ 0 ↔ answer T nfc k c ≠ 0 := by
  rw [← bits_answer]
  have h : byte (T.quick c) < 256 := Nat.mod_lt _ (by decide)
  have all : ∀ nfc k : Bool, ∀ w : Fin 256, w.1 &&& (3 <<< bits nfc k) ≠ 0 ↔ (w.1 >>> bits nfc k) &&& 3 ≠ 0 := by decide +kernel
  exact all nfc k ⟨_, h⟩
/-- A fall in s after a character of the class p -/
def FallsIn (p : Nat) (s : List Nat) (i : Nat) : Prop := ∃ b, s[i]? = some b ∧ class' T b ≠ 0 ∧ class' T b < (if i = 0 then p else class' T (s.getD (i - 1) 0))
theorem falls_cons (p c : Nat) (s : List Nat) (i : Nat) : FallsIn T p (c :: s) (i + 1) ↔ FallsIn T (class' T c) s i := by
  unfold FallsIn
  cases i with
  | zero => simp
  | succ i => simp
theorem falls_zero (p c : Nat) (s : List Nat) : FallsIn T p (c :: s) 0 ↔ class' T c ≠ 0 ∧ class' T c < p := by simp [FallsIn]
theorem falls_eq (s : List Nat) (i : Nat) : FallsIn T 0 s i ↔ Falls T s i := by
  unfold FallsIn Falls
  cases i with
  | zero => simp
  | succ i =>
    constructor
    · rintro ⟨b, h, n, l⟩
      have k : i < s.length := by have := (List.getElem?_eq_some_iff.1 h).1; omega
      refine ⟨s.getD i 0, b, by omega, by simp [List.getD_eq_getElem?_getD, k], h, n, by simpa using l⟩
    · rintro ⟨a, b, _, ha, h, n, l⟩
      refine ⟨b, h, n, ?_⟩
      simp only [Nat.add_sub_cancel] at ha
      simpa [List.getD_eq_getElem?_getD, ha] using l
theorem ex_cons (P : Nat → Prop) : (∃ i, P i) ↔ P 0 ∨ ∃ i, P (i + 1) := by
  constructor
  · rintro ⟨_ | i, h⟩
    · exact .inl h
    · exact .inr ⟨i, h⟩
  · rintro (h | ⟨i, h⟩) <;> exact ⟨_, h⟩
theorem all_law (nfc k : Bool) (s : List Nat) (p r : Nat) (hr : r ≤ 1) :
    (quickLoop T (bits nfc k) false s p r = 2 ↔ (∃ i, FallsIn T p s i) ∨ ∃ c ∈ s, answer T nfc k c = 2) ∧
    (quickLoop T (bits nfc k) false s p r = 1 ↔ (¬ ∃ i, FallsIn T p s i) ∧ (∀ c ∈ s, answer T nfc k c ≠ 2) ∧ (r = 1 ∨ ∃ c ∈ s, answer T nfc k c = 1)) ∧ quickLoop T (bits nfc k) false s p r ≤ 2 := by
  induction s generalizing p r with
  | nil => simp [quickLoop, FallsIn]; omega
  | cons c s ih =>
    have e : quickLoop T (bits nfc k) false (c :: s) p r = if class' T c ≠ 0 ∧ class' T c < p then 2 else if answer T nfc k c = 2 then 2 else quickLoop T (bits nfc k) false s (class' T c) (if answer T nfc k c = 1 then 1 else r) := by
      rw [quickLoop]; simp only [bits_answer, Bool.false_eq_true, if_false]; rfl
    have x : (∃ i, FallsIn T p (c :: s) i) ↔ (class' T c ≠ 0 ∧ class' T c < p) ∨ ∃ i, FallsIn T (class' T c) s i := by
      rw [ex_cons, falls_zero]; simp only [falls_cons]
    rw [e, x]
    by_cases f : class' T c ≠ 0 ∧ class' T c < p
    · simp [f]
    · by_cases q : answer T nfc k c = 2
      · simp [f, q]
      · obtain ⟨i1, i2, i3⟩ := ih (class' T c) (if answer T nfc k c = 1 then 1 else r) (by split <;> omega)
        rw [if_neg f, if_neg q, i1, i2]
        refine ⟨by simp [f, q], ?_, i3⟩
        by_cases o : answer T nfc k c = 1 <;> simp [f, q, o]
theorem yes_law (nfc k : Bool) (s : List Nat) (p : Nat) :
    (quickLoop T (bits nfc k) true s p 0 = 0 ↔ (¬ ∃ i, FallsIn T p s i) ∧ ∀ c ∈ s, answer T nfc k c = 0) ∧
    (quickLoop T (bits nfc k) true s p 0 = 2 ↔ ∃ i, FallsIn T p s i ∧ ∀ c ∈ s.take i, answer T nfc k c = 0) ∧ quickLoop T (bits nfc k) true s p 0 ≤ 2 := by
  induction s generalizing p with
  | nil => simp [quickLoop, FallsIn]
  | cons c s ih =>
    have e : quickLoop T (bits nfc k) true (c :: s) p 0 = if class' T c ≠ 0 ∧ class' T c < p then 2 else if answer T nfc k c ≠ 0 then 1 else quickLoop T (bits nfc k) true s (class' T c) 0 := by
      rw [quickLoop]; simp only [bits_mask, if_true]; rfl
    have x : (∃ i, FallsIn T p (c :: s) i) ↔ (class' T c ≠ 0 ∧ class' T c < p) ∨ ∃ i, FallsIn T (class' T c) s i := by
      rw [ex_cons, falls_zero]; simp only [falls_cons]
    have y : (∃ i, FallsIn T p (c :: s) i ∧ ∀ c' ∈ (c :: s).take i, answer T nfc k c' = 0) ↔ (class' T c ≠ 0 ∧ class' T c < p) ∨ answer T nfc k c = 0 ∧ ∃ i, FallsIn T (class' T c) s i ∧ ∀ c' ∈ s.take i, answer T nfc k c' = 0 := by
      rw [ex_cons, falls_zero]
      simp only [falls_cons, List.take_zero, List.not_mem_nil, false_implies, implies_true, and_true, List.take_succ_cons, List.forall_mem_cons]
      constructor
      · rintro (h | ⟨i, h, a, b⟩)
        · exact .inl h
        · exact .inr ⟨a, i, h, b⟩
      · rintro (h | ⟨a, i, h, b⟩)
        · exact .inl h
        · exact .inr ⟨i, h, a, b⟩
    rw [e, x, y]
    by_cases f : class' T c ≠ 0 ∧ class' T c < p
    · simp [f]
    · by_cases q : answer T nfc k c = 0
      · obtain ⟨i1, i2, i3⟩ := ih (class' T c)
        rw [if_neg f, if_neg (by simpa using q), i1, i2]
        exact ⟨by simp [f, q], by simp [f, q], i3⟩
      · simp [f, q]
theorem names_form (form : String) (nfc k : Bool) (h : Names form nfc k) : formOf form = some (nfc, k) := by
  unfold Names at h; subst h; cases nfc <;> cases k <;> rfl

theorem law : Law fns where
  insertion := insertion_law
  found l code r h hr a b := (find_law l code h).1 r hr a b
  notFound l code h no := (find_law l code h).2 no
  quickOlder _ _ _ _ _ := rfl
  quickAscii T s nfc k y h := by
    have : s.all (· < 128) = true := by rw [List.all_eq_true]; intro c hc; simpa using h c hc
    simp [fns, quickcheck, this]
  quickAll T s nfc k h := by
    have a : ¬ s.all (· < 128) = true := by rw [List.all_eq_true]; intro z; exact h fun c hc => by simpa using z c hc
    have e : fns.quickcheck T false s nfc k false = quickLoop T (bits nfc k) false s 0 0 := by
      show quickcheck T false s nfc k false = _; unfold quickcheck; rw [if_neg (by simp), if_neg a]; rfl
    have l := all_law T nfc k s 0 0 (by omega)
    simp only [falls_eq, show ¬ (0 : Nat) = 1 by omega, false_or] at l
    rw [e]; exact l
  quickYes T s nfc k h := by
    have a : ¬ s.all (· < 128) = true := by rw [List.all_eq_true]; intro z; exact h fun c hc => by simpa using z c hc
    have e : fns.quickcheck T false s nfc k true = quickLoop T (bits nfc k) true s 0 0 := by
      show quickcheck T false s nfc k true = _; unfold quickcheck; rw [if_neg (by simp), if_neg a]; rfl
    have l := yes_law T nfc k s 0
    simp only [falls_eq] at l
    rw [e]; exact l
  emptyIs _ _ _ _ := rfl
  isNormalized T W o form nfc k s h n := by
    have l : ¬ s.length = 0 := fun z => h (List.length_eq_zero_iff.1 z)
    show Ucn.isNormalized T W o form s = if quickcheck T o.older s nfc k false = 0 then _ else if quickcheck T o.older s nfc k false = 2 then _ else _
    have b : quickcheck T o.older s nfc k false ≤ 2 := by
      cases o.older
      · by_cases a : s.all (· < 128) = true
        · simp [quickcheck, a]
        · unfold quickcheck; rw [if_neg (by simp), if_neg a]; exact (all_law T nfc k s 0 0 (by omega)).2.2
      · simp [quickcheck]
    unfold Ucn.isNormalized
    rw [if_neg l, names_form form nfc k n]
    dsimp only
    generalize quickcheck T o.older s nfc k false = m at b
    have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with m | m | m <;> subst m
    · rfl
    · simp only [if_true, Nat.one_ne_zero, if_false, show ¬ (1 : Nat) = 2 by omega]
      cases W nfc o k s with
      | error e => rfl
      | ok r => simp only [Out.bool.injEq]; by_cases z : r = s
                · simp [z]
                · have : ¬ s = r := fun q => z q.symm
                  simp [z, this]
    · rfl
  otherIs T W o form s h n := by
    have l : ¬ s.length = 0 := fun z => h (List.length_eq_zero_iff.1 z)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
    obtain ⟨a, b, c, d⟩ := n
    show Ucn.isNormalized T W o form s = _
    simp [Ucn.isNormalized, h, formOf, a, b, c, d]
  emptyNormalize _ _ _ _ := rfl
  normalize T W o form nfc k s h n := by
    have l : ¬ s.length = 0 := fun z => h (List.length_eq_zero_iff.1 z)
    show Ucn.normalize T W o form s = if quickcheck T o.older s nfc k true = 0 then _ else _
    unfold Names at n
    subst n
    unfold Ucn.normalize
    rw [if_neg l]
    cases nfc <;> cases k <;> (simp; split <;> first | rfl | (split <;> simp_all))
  otherNormalize T W o form s h n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
    obtain ⟨a, b, c, d⟩ := n
    show Ucn.normalize T W o form s = _
    simp [Ucn.normalize, h, a, b, c, d]

end PyLean.CoreLibs.Ucn
